"""ApproxMC versus Ganak: runtime/accuracy over width, depth and precision."""
import argparse
import csv
import hashlib
import json
import math
import os
import platform
import random
import subprocess
import sys
from datetime import datetime, timezone
from fractions import Fraction as F
from importlib.metadata import version
from pathlib import Path
from time import perf_counter

from relu_quadrature import build_problem, ganak_counter
from run_benchmarks import hardware_info

ROOT = Path(__file__).resolve().parent
DIMENSION = 8


def network(width, depth, dimension=DIMENSION):
    """Compose triangular waves separately in each coordinate; no identity padding.

    T_n(x) = 2n ReLU(x) + 4n sum_{j=1}^{2n-1} (-1)^j ReLU(x-j/(2n)).
    Each T_n preserves the uniform distribution on [0,1]. The output is
    1/8 + sum_i T_n^depth(x_i)/(2d), with exact integral 3/8 and range [1/8,5/8].
    """
    block, remainder = divmod(width, dimension)
    if remainder or block < 2 or block & (block - 1) or depth < 1:
        raise ValueError("width/dimension must be a power of two >=2; depth >=1")
    coefficients = [block] + [2 * block * (-1)**j for j in range(1, block)]
    weights = [[[int(axis == i) for i in range(dimension)]
                for axis in range(dimension) for _ in range(block)]]
    offsets = [-F(j, block) for _ in range(dimension) for j in range(block)]
    biases = [offsets]
    for _ in range(depth - 1):
        weights.append([[coefficients[j] if axis == i else 0
                         for i in range(dimension) for j in range(block)]
                        for axis in range(dimension) for _ in range(block)])
        biases.append(offsets[:])
    weights.append([[F(c, 2 * dimension) for _ in range(dimension) for c in coefficients]])
    biases.append([F(1, 8)])
    return weights, biases


def precisions(width, depth, k, dimension=DIMENSION):
    # Leave k effective bits after all folds. Explicit m avoids the much looser
    # product-of-row-sums Lipschitz certificate for this oscillatory family.
    return k + depth * ((width // dimension).bit_length() - 1)


def grid_reference(k, dimension=DIMENSION):
    """Exact quantized tensor-grid mean via convolution of one-coordinate masses.

    With m=k+depth*log2(width/d), each composed wave takes values j/2^k;
    endpoint masses are 1, interior masses 2, normalized by 2^(k+1).
    All convolution arithmetic uses Python integers (no FFT/roundoff).
    """
    size = 1 << k
    masses = [1] + [2] * (size - 1) + [1]
    distribution = [1]
    for _ in range(dimension):
        new = [0] * (len(distribution) + size)
        for i, a in enumerate(distribution):
            for j, b in enumerate(masses):
                new[i+j] += a*b
        distribution = new
    numerator = sum(mass * (F(size, 8) + F(s, 2*dimension)).__floor__()
                    for s, mass in enumerate(distribution))
    return F(numerator, (2*size)**dimension * size)


def count_approxmc(cnf, epsilon, delta, seed):
    import pyapproxmc
    solver = pyapproxmc.Counter(epsilon=epsilon, delta=delta, seed=seed)
    solver.add_clauses([list(c) for c in cnf.clauses])
    cell, hashes = solver.count(cnf.input_variables)
    return int(cell) << int(hashes)


def worker(job):
    weights, biases = network(job['width'], job['depth'])
    # Imports and a tiny native warmup are outside the deadline and timer.
    if job['method'] == 'approxmc':
        import pyapproxmc
        warm = pyapproxmc.Counter()
        warm.add_clause([1])
        warm.count()
    else:
        from pyganak import Counter
        warm = Counter(seed=0)
        warm.new_vars(1)
        warm.add_clause([1])
        warm.count()
    print('READY', flush=True)
    start = perf_counter()
    problem = build_problem(weights, biases, job['k'], input_bits=job['m'])
    built = perf_counter()
    base = dict(build_seconds=built-start, variables=problem.cnf.nvars,
                clauses=len(problem.cnf.clauses), support_variables=len(problem.cnf.input_variables))
    print('BUILT ' + json.dumps(base), flush=True)
    count = (count_approxmc(problem.cnf, job['epsilon'], job['delta'], job['solver_seed'])
             if job['method'] == 'approxmc' else ganak_counter(problem.cnf))
    counted = perf_counter()
    estimate = F(count, 1 << (DIMENSION*job['m'] + job['k']))
    reference, grid = F(3, 8), F(job['grid_reference'])
    eps = F(str(job['epsilon']))
    # Family-specific grid bias is known exactly; interval covers the integral
    # with the counter's per-call confidence, without treating PAC as certainty.
    bias = abs(grid-reference)
    lower = max(F(0), estimate/(1+eps)-bias)
    upper = estimate*(1+eps)+bias
    result = base | dict(status='ok', count=str(count), estimate=str(estimate),
        relative_error=float(abs(estimate-reference)/reference),
        relative_count_error=float(abs(estimate-grid)/grid),
        pac_count_covered=int(estimate/(1+eps) <= grid <= estimate*(1+eps)),
        integral_lower=str(lower), integral_upper=str(upper),
        count_seconds=counted-built, seconds=perf_counter()-start)
    if job['method'] == 'ganak' and estimate != grid:
        raise AssertionError(f'Ganak count disagrees with independent grid oracle: {estimate} != {grid}')
    print('RESULT ' + json.dumps(result), flush=True)


def trial(job, timeout):
    env = os.environ.copy()
    for name in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
        env[name] = '1'
    with subprocess.Popen([sys.executable, '-u', str(Path(__file__).resolve()),
                           '--worker', json.dumps(job)], stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True, env=env) as proc:
        # Startup is bounded separately; benchmark deadline starts at READY.
        import selectors
        with selectors.DefaultSelector() as selector:
            selector.register(proc.stdout, selectors.EVENT_READ)
            if not selector.select(60):
                proc.kill()
                proc.communicate()
                raise RuntimeError('worker startup exceeded 60 seconds')
            if proc.stdout.readline().strip() != 'READY':
                proc.kill()
                output, errors = proc.communicate()
                raise RuntimeError('worker failed before READY: ' + errors + output)
        try:
            output, errors = proc.communicate(timeout=timeout)
            timed_out = False
        except subprocess.TimeoutExpired:
            proc.kill()
            output, errors = proc.communicate()
            timed_out = True
        base = {}
        for line in output.splitlines():
            if line.startswith('BUILT '):
                base = json.loads(line[6:])
            if line.startswith('RESULT ') and not timed_out:
                return json.loads(line[7:])
        if timed_out:
            return base | dict(status='timeout')
        raise RuntimeError(f'worker exit {proc.returncode}: {errors}\n{output}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--widths', type=int, nargs='+', default=[16, 32, 64, 128])
    parser.add_argument('--depths', type=int, nargs='+', default=[1, 2, 4, 8])
    parser.add_argument('--base-width', type=int, default=16)
    parser.add_argument('--bits', type=int, nargs='+', default=[4, 6])
    parser.add_argument('--epsilons', type=float, nargs='+', default=[0.8, 0.4])
    parser.add_argument('--delta', type=float, default=0.2)
    parser.add_argument('--repeats', type=int, default=3)
    parser.add_argument('--timeout', type=float, default=15)
    parser.add_argument('--seed', type=int, default=20261130)
    parser.add_argument('--output', type=Path, default=ROOT/'approxmc_timings.csv')
    parser.add_argument('--worker', help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker:
        worker(json.loads(args.worker))
        return
    cases = sorted({(w, 1) for w in args.widths} | {(args.base_width, d) for d in args.depths})
    if (args.repeats < 1 or args.timeout <= 0 or not math.isfinite(args.timeout)
            or not 0 < args.delta < 1 or any(not 0 < e <= 1 for e in args.epsilons)
            or min(args.bits) < 3 or args.seed < 0):
        parser.error('invalid repetitions, timeout, delta, epsilon, bits (>=3), or seed')
    for w, d in cases:
        try:
            network(w, d)
        except ValueError as exc:
            parser.error(str(exc))
    grids = {k: grid_reference(k) for k in args.bits}
    jobs = []
    for width, depth in cases:
        weights, biases = network(width, depth)
        for k in args.bits:
            for method, epsilon in [('ganak', 0.0)] + [('approxmc', e) for e in args.epsilons]:
                for repeat in range(1, args.repeats+1):
                    jobs.append(dict(width=width, depth=depth, dimension=DIMENSION,
                        parameters=sum(len(r) for mat in weights for r in mat)+sum(map(len,biases)),
                        nonzero_parameters=sum(v != 0 for mat in weights for r in mat for v in r)
                            +sum(v != 0 for b in biases for v in b),
                        k=k, m=precisions(width, depth, k), method=method, epsilon=epsilon,
                        delta=args.delta if method == 'approxmc' else 0.0, repeat=repeat,
                        solver_seed=(args.seed+repeat) % (2**31) if method == 'approxmc' else 0,
                        reference='3/8', grid_reference=str(grids[k]),
                        quadrature_relative_error=float(abs(grids[k]-F(3,8))/F(3,8)),
                        timeout_seconds=args.timeout))
    random.Random(args.seed).shuffle(jobs)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    metadata = args.output.with_name(args.output.stem+'_environment.json')
    meta = dict(started_utc=datetime.now(timezone.utc).isoformat(),
        platform=platform.platform(), python=platform.python_version(), hardware=hardware_info(),
        packages={p: version(p) for p in ('pyapproxmc','pyganak','numpy','matplotlib')},
        arguments=vars(args) | dict(output=str(args.output)), threads=1,
        timing='Sequential fresh workers; imports, fixture creation, warmup and reference excluded. '
               'Build, solver setup, clause transfer, counting and postprocessing included.',
        family='Separable composed triangular waves; exact integral 3/8; range [1/8,5/8].',
        projection='Input and threshold bits form an independent support; gates have unique extensions.',
        guarantee='ApproxMC multiplicative (1+epsilon) interval with per-call confidence 1-delta. '
                  'Ganak uses its default probabilistic component cache.',
        source_sha256={name: hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
                       for name in ('benchmark_approxmc.py','relu_quadrature.py')})
    metadata.write_text(json.dumps(meta, indent=2)+'\n')
    fields = list(jobs[0]) + ['status','variables','clauses','support_variables','count','estimate',
        'relative_error','relative_count_error','pac_count_covered','integral_lower','integral_upper',
        'build_seconds','count_seconds','seconds']
    with args.output.open('w', newline='') as out:
        writer = csv.DictWriter(out, fields, lineterminator='\n')
        writer.writeheader()
        for index, job in enumerate(jobs, 1):
            result = trial(job, args.timeout)
            writer.writerow(job | result)
            out.flush()
            print(f'{index}/{len(jobs)} W={job["width"]} D={job["depth"]} k={job["k"]} '
                  f'{job["method"]} eps={job["epsilon"]}: {result["status"]}'
                  + (f' {result["seconds"]:.3f}s error={result["relative_error"]:.2%}'
                     if result['status'] == 'ok' else ''), flush=True)
    meta['completed_utc'] = datetime.now(timezone.utc).isoformat()
    meta['data_sha256'] = hashlib.sha256(args.output.read_bytes()).hexdigest()
    metadata.write_text(json.dumps(meta, indent=2)+'\n')


if __name__ == '__main__':
    main()
