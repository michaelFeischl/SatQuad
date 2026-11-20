"""SAT wall time versus 8D network size at a fixed certified relative tolerance."""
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

from relu_quadrature import approximate, build_problem
from run_benchmarks import hardware_info

ROOT = Path(__file__).resolve().parent
DIMENSION = 8


def widths(level):
    """Alternate doubling half and then all coordinate blocks."""
    q, half = divmod(level, 2)
    return [2 ** (q + (half and i < DIMENSION // 2)) for i in range(DIMENSION)]


def network(level):
    sizes = widths(level)
    weights = [[[int(j == axis) for j in range(DIMENSION)]
                for axis, n in enumerate(sizes) for _ in range(n)],
               [[F(1, 2 * DIMENSION * n) for n in sizes for _ in range(n)]]]
    biases = [[-F(2 * i + 1, 2 * n) for n in sizes for i in range(n)], [F(1, 8)]]
    return weights, biases


def integral(level):
    return F(5, 24) - sum(F(1, n * n) for n in widths(level)) / (48 * DIMENSION)


def output_bits(tolerance):
    # All integrals >= 3/16. The default absolute certificate <= 3/2 * 2^-k.
    k = 1
    while F(3, 2 * 2**k) > tolerance * F(3, 16):
        k += 1
    return k


def worker(level, k):
    weights, biases = network(level)
    warm_w, warm_b = network(0)
    approximate(warm_w, warm_b, k=2)  # Untimed native import and warm-up.
    print("READY", flush=True)
    result = approximate(weights, biases, k=k)
    exact = integral(level)
    error = abs(result.estimate - exact)
    assert error <= result.error_bound
    record = dict(status="ok", estimate=str(result.estimate), count=result.count,
                  absolute_error=str(error), relative_error=float(error / exact),
                  bound=str(result.error_bound), relative_bound=float(result.error_bound / exact),
                  variables=result.variables, clauses=result.clauses, m=result.m,
                  build_seconds=result.build_seconds, count_seconds=result.count_seconds,
                  seconds=result.total_seconds)
    print("RESULT " + json.dumps(record), flush=True)


def trial(level, k, timeout):
    env = os.environ.copy()
    for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
        env[name] = "1"
    with subprocess.Popen([sys.executable, "-u", str(Path(__file__).resolve()),
                           "--worker", str(level), str(k)], stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True, env=env) as proc:
        # Start the deadline after imports, fixture construction and warm-up.
        for line in proc.stdout:
            if line.strip() == "READY":
                break
        else:
            raise RuntimeError("worker did not become ready: " + proc.stderr.read())
        try:
            output, errors = proc.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.communicate()
            return {"status": "timeout"}
        if proc.returncode:
            raise RuntimeError(errors + output)
        return json.loads(next(line[7:] for line in output.splitlines() if line.startswith("RESULT ")))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--levels", type=int, nargs="+", default=list(range(7)))
    parser.add_argument("--relative-tolerance", type=F, default=F(1, 10))
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--timeout", type=float, default=60)
    parser.add_argument("--seed", type=int, default=20261120)
    parser.add_argument("--output", type=Path, default=ROOT / "size_timings.csv")
    parser.add_argument("--worker", type=int, nargs=2, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker:
        worker(*args.worker)
        return
    if min(args.levels) < 0 or args.repeats < 1 or args.timeout <= 0 or not 0 < args.relative_tolerance < 1:
        parser.error("invalid size, repetitions, timeout or relative tolerance")
    k = output_bits(args.relative_tolerance)
    cases = {}
    for level in args.levels:
        w, b = network(level)
        problem = build_problem(w, b, k)
        exact = integral(level)
        assert problem.error_bound / exact <= args.relative_tolerance
        cases[level] = dict(level=level, dimension=DIMENSION, hidden_neurons=sum(widths(level)),
                            parameters=sum(len(row) for mat in w for row in mat) + sum(map(len, b)),
                            nonzero_parameters=sum(v != 0 for mat in w for row in mat for v in row)
                                               + sum(v != 0 for vec in b for v in vec),
                            k=k, m=problem.input_bits, reference=str(exact),
                            bound=str(problem.error_bound), relative_bound=float(problem.error_bound / exact),
                            relative_tolerance=str(args.relative_tolerance),
                            variables=problem.cnf.nvars, clauses=len(problem.cnf.clauses),
                            timeout_seconds=args.timeout, seed=args.seed)
    meta = dict(started_utc=datetime.now(timezone.utc).isoformat(), platform=platform.platform(),
                python=platform.python_version(), hardware=hardware_info(),
                packages={name: version(name) for name in ("pyganak", "numpy", "matplotlib")},
                levels=args.levels, repeats=args.repeats, timeout_seconds=args.timeout,
                relative_tolerance=str(args.relative_tolerance), k=k, seed=args.seed,
                threads=1, solver_seed=0,
                source_sha256={name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                               for name in ("benchmark_size.py", "relu_quadrature.py")})
    metadata = args.output.with_name(args.output.stem + "_environment.json")
    metadata.write_text(json.dumps(meta, indent=2) + "\n")
    jobs = [(level, repeat) for level in args.levels for repeat in range(1, args.repeats + 1)]
    random.Random(args.seed).shuffle(jobs)
    fields = list(cases[args.levels[0]]) + ["repeat", "status", "estimate", "count", "absolute_error",
                                         "relative_error", "build_seconds", "count_seconds", "seconds"]
    with args.output.open("w", newline="") as f:
        writer = csv.DictWriter(f, fields, lineterminator="\n")
        writer.writeheader()
        for level, repeat in jobs:
            record = cases[level] | dict(repeat=repeat) | trial(level, k, args.timeout)
            writer.writerow(record)
            f.flush()
            print(f'H={record["hidden_neurons"]}, repeat={repeat}: {record["status"]}'
                  + (f', {record["seconds"]:.3f}s, relative error {record["relative_error"]:.3%}'
                     if record["status"] == "ok" else f', deadline {args.timeout:g}s'), flush=True)
    meta["completed_utc"] = datetime.now(timezone.utc).isoformat()
    meta["data_sha256"] = hashlib.sha256(args.output.read_bytes()).hexdigest()
    metadata.write_text(json.dumps(meta, indent=2) + "\n")


if __name__ == "__main__":
    main()
