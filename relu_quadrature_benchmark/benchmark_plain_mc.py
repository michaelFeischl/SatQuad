"""Plain uniform MC on exactly the architectures used in the ApproxMC sweep."""
import argparse
import csv
import hashlib
import json
import math
import os
import platform
import random
from datetime import datetime, timezone
from importlib.metadata import version
from pathlib import Path
from time import perf_counter

# Set before importing NumPy/BLAS, including when run without a shell wrapper.
for name in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[name] = '1'

import numpy as np
from benchmark_approxmc import DIMENSION, ROOT, network
from network_utils import BATCH, Network, evaluate
from run_benchmarks import hardware_info


def timed_mc(weights, biases, samples, seed):
    start = perf_counter()
    layers = Network(weights, biases).arrays()
    rng = np.random.default_rng(seed)
    prepared = perf_counter()
    total = 0.0
    for first in range(0, samples, BATCH):
        x = rng.random((min(BATCH, samples-first), DIMENSION))
        total += float(evaluate(x, layers).sum())
    estimate = total/samples
    return dict(estimate=estimate, relative_error=abs(estimate-3/8)/(3/8),
                setup_seconds=prepared-start, seconds=perf_counter()-start)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--architectures-from', type=Path, default=ROOT/'approxmc_timings.csv')
    parser.add_argument('--powers', type=int, nargs='+', default=[8,12,16,20])
    parser.add_argument('--repeats', type=int, default=11)
    parser.add_argument('--seed', type=int, default=20261130)
    parser.add_argument('--output', type=Path, default=ROOT/'plain_mc_timings.csv')
    args = parser.parse_args()
    if min(args.powers) < 0 or args.repeats < 1 or args.seed < 0:
        parser.error('sample powers and seed must be nonnegative; repetitions positive')
    with args.architectures_from.open() as source:
        architectures = sorted({(int(r['width']),int(r['depth'])) for r in csv.DictReader(source)})
    fixtures = {case: network(*case) for case in architectures}
    # Warm NumPy evaluation once for each architecture, outside all timers.
    for w, b in fixtures.values():
        evaluate(np.zeros((32,DIMENSION)), Network(w,b).arrays())
    jobs = [(w,d,p,r) for w,d in architectures for p in args.powers for r in range(1,args.repeats+1)]
    random.Random(args.seed).shuffle(jobs)
    meta = dict(started_utc=datetime.now(timezone.utc).isoformat(), platform=platform.platform(),
        python=platform.python_version(), hardware=hardware_info(), numpy=version('numpy'), threads=1,
        arguments=vars(args) | dict(output=str(args.output), architectures_from=str(args.architectures_from)),
        timing='Sequential MC trials in one process after warmup. Includes array conversion, RNG setup, '
               'uniform full-cube sampling, full dense network evaluation, reduction and averaging. '
               'Excludes rational fixture construction. Sample budgets run to completion, without a deadline.',
        reference='Exact integral 3/8. Exact variance 1/384, hence theoretical relative RMSE sqrt(1/(54*N)).',
        seeds='Each independent RNG uses SeedSequence([seed,width,depth,power,repeat]).',
        source_sha256={name:hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
                       for name in ('benchmark_plain_mc.py','benchmark_approxmc.py','network_utils.py')},
        architecture_source_sha256=hashlib.sha256(args.architectures_from.read_bytes()).hexdigest())
    args.output.parent.mkdir(parents=True,exist_ok=True)
    metadata=args.output.with_name(args.output.stem+'_environment.json')
    metadata.write_text(json.dumps(meta,indent=2)+'\n')
    fields=['width','depth','dimension','method','samples','repeat','seed','reference','status',
            'estimate','relative_error','theoretical_relative_rmse','setup_seconds','seconds']
    with args.output.open('w',newline='') as out:
        writer=csv.DictWriter(out,fields,lineterminator='\n')
        writer.writeheader()
        for index,(w,d,p,r) in enumerate(jobs,1):
            seed=[args.seed,w,d,p,r]
            result=timed_mc(*fixtures[w,d],1 << p,seed)
            writer.writerow(dict(width=w,depth=d,dimension=DIMENSION,method='mc',samples=1 << p,
                repeat=r,seed=json.dumps(seed),reference='3/8',status='ok',
                theoretical_relative_rmse=math.sqrt(1/(54*(1 << p))),**result))
            out.flush()
            if index % 20 == 0 or index == len(jobs):
                print(f'{index}/{len(jobs)} MC trials complete',flush=True)
    meta['completed_utc']=datetime.now(timezone.utc).isoformat()
    meta['data_sha256']=hashlib.sha256(args.output.read_bytes()).hexdigest()
    metadata.write_text(json.dumps(meta,indent=2)+'\n')


if __name__=='__main__':
    main()
