"""Search for an ApproxMC/plain-MC crossover at width 16 and hidden depth 8.

Screen all (precision, tolerance) pairs once; repeat every completed setting
with fresh held-out seeds. Screening trials never enter validation RMSE.
"""
import argparse
import csv
import hashlib
import json
import math
import platform
import random
from datetime import datetime, timezone
from fractions import Fraction as F
from importlib.metadata import version
from pathlib import Path

from benchmark_approxmc import ROOT, grid_reference, precisions, trial
from benchmark_plain_mc import timed_mc, network, np, Network, evaluate
from run_benchmarks import hardware_info


def exact_grid(k):
    """Exact floor-grid mean for this eight-dimensional family, k >= 4.

    Each wave takes j/2^k with endpoint weights 1 and interior weights 2.
    Modulo 16, j is uniform for k>=4, hence so is the sum of eight j's.
    The fractional part discarded by floor therefore has mean 15/32.
    E[F] is 3/8 on this grid before quantization, giving the formula below.
    This is an untimed reference only; it is never supplied to either solver.
    """
    if k < 4:
        raise ValueError('closed-form oracle requires k >= 4')
    return F(3,8)-F(15,32*(1 << k))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits',type=int,nargs='+',default=[8,12,16])
    parser.add_argument('--epsilons',type=float,nargs='+',default=[.2,.1,.05,.01])
    parser.add_argument('--delta',type=float,default=.2)
    parser.add_argument('--timeout',type=float,default=60)
    parser.add_argument('--repeats',type=int,default=5)
    parser.add_argument('--mc-powers',type=int,nargs='+',default=[18,20,22,24])
    parser.add_argument('--mc-repeats',type=int,default=11)
    parser.add_argument('--seed',type=int,default=20261201)
    parser.add_argument('--output',type=Path,default=ROOT/'high_accuracy_timings.csv')
    args=parser.parse_args()
    if (min(args.bits)<4 or any(not 0<e<=1 for e in args.epsilons) or not 0<args.delta<1
            or not 0<args.timeout<math.inf or min(args.repeats,args.mc_repeats)<1
            or min(args.mc_powers)<0 or args.seed<0):
        parser.error('invalid precision, tolerance, timeout, repetitions or seed')
    args.output.parent.mkdir(parents=True,exist_ok=True)
    metadata=args.output.with_name(args.output.stem+'_environment.json')
    meta=dict(started_utc=datetime.now(timezone.utc).isoformat(),
        arguments=vars(args)|dict(output=str(args.output)), hardware=hardware_info(),
        platform=platform.platform(),python=platform.python_version(),
        packages={p:version(p) for p in ('pyapproxmc','pyganak','numpy','matplotlib')},threads=1,
        architecture=dict(width=16,depth=8,dimension=8,reference='3/8'),
        protocol='One screening seed for every precision/tolerance. All successful settings get '
                 'five fresh-seed validation trials by default; screening is excluded from RMSE. '
                 'A screening timeout skips validation, without imputing error or additional timeouts. '
                 'Validation timeouts do not stop remaining repeats. All jobs run sequentially.',
        timing='Counters use fresh warmed workers with a deadline after READY, including build, setup, '
               'clause transfer, count and postprocessing. MC includes array conversion, RNG setup, '
               'sampling, dense network evaluation and averaging; fixed budgets run to completion.',
        reference='For k>=4 exact discretized mean is 3/8 - 15/(32*2^k). '
                  'MC theoretical relative RMSE is 1/sqrt(54*N). Neither estimator uses these oracles.',
        source_sha256={name:hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in
            ('benchmark_high_accuracy.py','benchmark_approxmc.py','benchmark_plain_mc.py',
             'relu_quadrature.py','network_utils.py')})
    metadata.write_text(json.dumps(meta,indent=2)+'\n')
    fields=['width','depth','dimension','method','phase','k','m','epsilon','delta','samples','repeat',
        'solver_seed','reference','grid_reference','quadrature_relative_error','timeout_seconds',
        'status','variables','clauses','support_variables','count','estimate','relative_error',
        'relative_count_error','pac_count_covered','integral_lower','integral_upper','build_seconds',
        'count_seconds','setup_seconds','seconds','theoretical_relative_rmse']
    def job(k,epsilon,phase,repeat):
        # Screening and validation have disjoint seeds. Validation seeds are
        # independent of which screening setting happened to look accurate.
        seed=(args.seed+(0 if phase=='screen' else 10000)+k*100+repeat)%(2**31)
        return dict(width=16,depth=8,dimension=8,method='approxmc',phase=phase,k=k,
            m=precisions(16,8,k),epsilon=epsilon,delta=args.delta,repeat=repeat,solver_seed=seed,
            reference='3/8',grid_reference=str(exact_grid(k)),
            quadrature_relative_error=float((F(3,8)-exact_grid(k))/F(3,8)),timeout_seconds=args.timeout)
    with args.output.open('w',newline='') as out:
        writer=csv.DictWriter(out,fields,lineterminator='\n')
        writer.writeheader()
        def record(j,result):
            writer.writerow(j|result)
            out.flush()
            print(f'{j["phase"]} {j["method"]} k={j.get("k", "-")} '
                  f'eps={j.get("epsilon", "-")} N={j.get("samples", "-")} '
                  f'repeat={j["repeat"]}: {result["status"]}'
                  +(f' {result["seconds"]:.4f}s error={result["relative_error"]:.5%}'
                    if result['status']=='ok' else ''),flush=True)
        candidates=[(k,e) for k in args.bits for e in args.epsilons]
        random.Random(args.seed).shuffle(candidates)
        accepted=[]
        for k,e in candidates:
            j=job(k,e,'screen',0)
            result=trial(j,args.timeout)
            record(j,result)
            if result['status']=='ok':
                accepted.append((k,e))
        meta['screening_successful_settings']=accepted
        metadata.write_text(json.dumps(meta,indent=2)+'\n')
        validation=[job(k,e,'validation',r) for k,e in accepted for r in range(1,args.repeats+1)]
        random.Random(args.seed+1).shuffle(validation)
        for j in validation:
            record(j,trial(j,args.timeout))
        w,b=network(16,8)
        evaluate(np.zeros((32,8)),Network(w,b).arrays())
        jobs=[(p,r) for p in args.mc_powers for r in range(1,args.mc_repeats+1)]
        random.Random(args.seed+2).shuffle(jobs)
        for p,r in jobs:
            seed=[args.seed,20000,p,r]
            j=dict(width=16,depth=8,dimension=8,method='mc',phase='validation',samples=1 << p,
                   repeat=r,solver_seed=json.dumps(seed),reference='3/8')
            result=timed_mc(w,b,1 << p,seed)|dict(status='ok',theoretical_relative_rmse=math.sqrt(1/(54*(1 << p))))
            record(j,result)
    meta['completed_utc']=datetime.now(timezone.utc).isoformat()
    meta['data_sha256']=hashlib.sha256(args.output.read_bytes()).hexdigest()
    metadata.write_text(json.dumps(meta,indent=2)+'\n')


if __name__=='__main__':
    main()
