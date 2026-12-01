"""Summarize the held-out high-accuracy crossover search without cherry-picking."""
import csv
import html
import json
import math
from collections import defaultdict
from pathlib import Path
from statistics import median

from plot_approxmc import plt
import numpy as np

ROOT=Path(__file__).resolve().parent


def summarize(rows, expected_repeats):
    groups=defaultdict(list)
    for r in rows:
        if r['phase']=='validation':
            key=(r['method'],int(r['k'] or 0),float(r['epsilon'] or 0),int(r['samples'] or 0))
            groups[key].append(r)
    result=[]
    for (method,k,epsilon,samples),trials in sorted(groups.items()):
        ok=[r for r in trials if r['status']=='ok']
        complete=len(ok)==len(trials)==expected_repeats[method]
        record=dict(method=method,k=k or '',epsilon=epsilon if method=='approxmc' else '',
            samples=samples or '',completed=len(ok),trials=len(trials),complete=complete,
            median_seconds=median(float(r['seconds']) for r in ok) if ok else '',
            relative_rmse='',rmse_bootstrap_lower='',rmse_bootstrap_upper='',
            theoretical_relative_rmse=math.sqrt(1/(54*samples)) if method=='mc' else '',
            relative_grid_bias=float(trials[0]['quadrature_relative_error']) if method=='approxmc' else '')
        # Incomplete groups get no RMSE, even when some estimates are available.
        if complete:
            errors=np.array([float(r['relative_error']) for r in ok])
            record['relative_rmse']=float(np.sqrt(np.mean(errors**2)))
            rng=np.random.default_rng([712,k,int(epsilon*10000),samples])
            bootstrap=np.sqrt(np.mean(rng.choice(errors,size=(10000,len(errors)),replace=True)**2,axis=1))
            record['rmse_bootstrap_lower'],record['rmse_bootstrap_upper']=map(float,np.quantile(bootstrap,[.025,.975]))
        result.append(record)
    return result


def comparisons(summary):
    ac=[r for r in summary if r['method']=='approxmc' and r['complete']]
    mc=[r for r in summary if r['method']=='mc' and r['complete']]
    wins=[(a,m) for a in ac for m in mc if a['median_seconds']<m['median_seconds']
          and a['relative_rmse']<m['relative_rmse']]
    beaten=[a for a in ac if any(m['median_seconds']<a['median_seconds']
            and m['relative_rmse']<a['relative_rmse'] for m in mc)]
    return wins,beaten


def main():
    source=ROOT/'high_accuracy_timings.csv'
    metadata=json.loads(source.with_name(source.stem+'_environment.json').read_text())
    with source.open() as stream:
        raw=list(csv.DictReader(stream))
    repeats={'approxmc':metadata['arguments']['repeats'],'mc':metadata['arguments']['mc_repeats']}
    summary=summarize(raw,repeats)
    with (ROOT/'high_accuracy_summary.csv').open('w',newline='') as out:
        writer=csv.DictWriter(out,list(summary[0]),lineterminator='\n')
        writer.writeheader()
        writer.writerows(summary)
    wins,beaten=comparisons(summary)
    approximate=[r for r in summary if r['method']=='approxmc' and r['complete']]
    mc=sorted([r for r in summary if r['method']=='mc' and r['complete']],key=lambda r:r['samples'])
    if wins:
        conclusion=f'{len(wins)} tested ApproxMC/MC pairs have lower observed RMSE and lower median time for ApproxMC. This is empirical evidence, not a guarantee.'
    else:
        conclusion='No crossover found: no completed ApproxMC setting was both faster and more accurate than a tested plain-MC setting.'
    conclusion+=f' Plain MC was both faster and more accurate than {len(beaten)} of {len(approximate)} fully validated ApproxMC settings.'
    fig,axes=plt.subplots(1,2,figsize=(13,5.6))
    colors={8:'#1879b8',12:'#d87417',16:'#8a5fa7'}
    for k in sorted({r['k'] for r in approximate}):
        group=sorted([r for r in approximate if r['k']==k],key=lambda r:r['epsilon'],reverse=True)
        for r in group:
            if r['relative_rmse']==0:
                continue
            x,y=r['median_seconds'],100*r['relative_rmse']
            axes[0].errorbar(x,y,yerr=[[max(0,y-100*r['rmse_bootstrap_lower'])],
                           [max(0,100*r['rmse_bootstrap_upper']-y)]],fmt='o',capsize=3,color=colors.get(k,'#777'))
            axes[0].annotate(f'ε={r["epsilon"]:g}',(x,y),xytext=(4,5),textcoords='offset points',fontsize=8,color=colors.get(k,'#777'))
        axes[0].plot([r['median_seconds'] for r in group],
                     [100*r['relative_rmse'] if r['relative_rmse'] else math.nan for r in group],
                     '-',color=colors.get(k,'#777'),label=f'ApproxMC k={k}')
    if mc:
        axes[0].plot([r['median_seconds'] for r in mc],[100*r['relative_rmse'] for r in mc],
                     's-',color='#26824a',label='Plain MC')
        axes[0].plot([r['median_seconds'] for r in mc],[100*r['theoretical_relative_rmse'] for r in mc],
                     '--',color='#81b895',label='MC theoretical RMSE')
        for r in mc:
            axes[0].annotate(f'$2^{{{r["samples"].bit_length()-1}}}$',
                            (r['median_seconds'],100*r['relative_rmse']),xytext=(4,5),textcoords='offset points',fontsize=8)
    axes[0].set_xscale('log')
    axes[0].set_yscale('log')
    axes[0].set_xlabel('Median total seconds')
    axes[0].set_ylabel('Relative RMSE (%)')
    axes[0].set_title('Held-out validation; screening trials excluded')
    axes[0].grid(alpha=.2)
    axes[0].legend(fontsize=8)
    screened=sorted([r for r in raw if r['phase']=='screen'],key=lambda r:(int(r['k']),-float(r['epsilon'])))
    positions=list(range(len(screened)))
    axes[1].barh(positions,[float(r['seconds']) if r['status']=='ok' else float(r['timeout_seconds']) for r in screened],
                 color=['#1879b8' if r['status']=='ok' else '#cccccc' for r in screened])
    axes[1].set_yticks(positions,[f'k={r["k"]}, ε={float(r["epsilon"]):g}' for r in screened])
    for i,r in enumerate(screened):
        if r['status']!='ok':
            axes[1].text(float(r['timeout_seconds'])*.97,i,'timeout',va='center',ha='right',fontsize=8)
    axes[1].invert_yaxis()
    axes[1].set_xlabel('Screening seconds (gray bars are deadline bounds)')
    axes[1].set_title('Full prespecified screen, including timeouts')
    axes[1].grid(axis='x',alpha=.2)
    fig.suptitle('Higher-accuracy search · width 16 · depth 8 · eight inputs',fontsize=15)
    fig.text(.5,.015,'ApproxMC error bars: descriptive 95% bootstrap intervals from validation trials. A timeout supplies no accuracy measurement.',ha='center',fontsize=9)
    fig.tight_layout(rect=(0,.05,1,.94))
    for suffix in ('.png','.pdf'):
        fig.savefig(ROOT/('high_accuracy_comparison'+suffix),dpi=180)
    plt.close(fig)
    table=''
    for r in summary:
        setting=f'k={r["k"]}, ε={r["epsilon"]}' if r['method']=='approxmc' else f'N={r["samples"]:,}'
        elapsed=f'{r["median_seconds"]:.3f}' if r['median_seconds']!='' else '—'
        error=f'{100*r["relative_rmse"]:.6f}' if r['relative_rmse']!='' else 'not estimated'
        ci=(f'{100*r["rmse_bootstrap_lower"]:.6f}–{100*r["rmse_bootstrap_upper"]:.6f}' if r['complete'] else '—')
        values=(r['method'],setting,f'{r["completed"]}/{r["trials"]}',elapsed,error,ci)
        table+='<tr>'+''.join(f'<td>{html.escape(str(v))}</td>' for v in values)+'</tr>\n'
    timeout_settings=[f'k={r["k"]}, ε={r["epsilon"]}' for r in screened if r['status']!='ok']
    best=min(approximate,key=lambda r:r['relative_rmse']) if approximate else None
    example=''
    if best and mc:
        m=mc[-1]
        example=(f'Lowest observed ApproxMC validation RMSE: {100*best["relative_rmse"]:.6f}% '
                 f'at k={best["k"]}, ε={best["epsilon"]}, in {best["median_seconds"]:.3f} s median. '
                 f'MC with {m["samples"]:,} samples achieved {100*m["relative_rmse"]:.6f}% '
                 f'in {m["median_seconds"]:.3f} s median (theoretical RMSE '
                 f'{100*m["theoretical_relative_rmse"]:.6f}%).')
    report=f'''<!doctype html><html lang="en"><meta charset="utf-8"><title>High-accuracy crossover search</title>
<style>body{{font:16px system-ui;max-width:1250px;margin:40px auto;padding:0 20px;color:#182431}}p{{line-height:1.6}}img{{width:100%}}table{{border-collapse:collapse;width:100%}}td,th{{padding:8px;border-bottom:1px solid #ddd;text-align:right}}</style>
<h1>Can higher accuracy produce an ApproxMC crossover?</h1>
<p><strong>{html.escape(conclusion)}</strong></p><p>{html.escape(example)}</p>
<p>One fixed network: eight inputs, hidden width 16, eight hidden layers, exact integral 3/8.
The prespecified precision/tolerance grid is shown in the screening panel. Each screen uses one seed
and a {metadata['arguments']['timeout']:g}-second deadline. Every setting that finishes gets {repeats['approxmc']}
fresh-seed validation trials. Screening estimates are excluded from RMSE. The selection depends only on completion,
not apparent accuracy. All validation repeats run even if a later one times out; incomplete groups receive no RMSE.
There are {repeats['mc']} independent plain-MC trials per sample budget. Timing includes compilation and solver setup
for ApproxMC and sampling, full dense network evaluation and averaging for MC, after warmup.</p>
<p>At high precision the exact quantized grid mean is 3/8 − 15/(32·2ᵏ). The absolute pre-quantization grid bias is zero
for this family. The floor bias decreases with k, but increasing k alone does not reduce randomized counting error.
ApproxMC δ={metadata['arguments']['delta']:g} throughout. Plain MC has theoretical relative RMSE 1/√(54N).
References are used only for assessing errors, never to correct either estimator.</p>
<img src="high_accuracy_comparison.png" alt="High-accuracy time-error comparison and complete screening outcomes">
<table><tr><th>Method</th><th>Setting</th><th>Completed</th><th>Median seconds</th><th>RMSE %</th><th>Bootstrap interval %</th></tr>{table}</table>
<p>Timed-out screening settings (validation not run): {html.escape('; '.join(timeout_settings))}.
Timeouts do not establish the eventual accuracy or completed runtime. This finite search cannot exclude a crossover
at untested settings or longer runtimes. Bootstrap intervals from a small repeat count are descriptive, not PAC guarantees.</p>
<p><a href="high_accuracy_timings.csv">All raw trials</a> · <a href="high_accuracy_summary.csv">Validation summary</a> ·
<a href="high_accuracy_timings_environment.json">Protocol, environment and source hashes</a></p></html>'''
    (ROOT/'high_accuracy_report.html').write_text(report)
    (ROOT/'high_accuracy_conclusion.json').write_text(json.dumps(dict(conclusion=conclusion,example=example,
        pairwise_crossover_count=len(wins),mc_dominated_approxmc_settings=len(beaten),
        validated_approxmc_settings=len(approximate),screen_timeouts=timeout_settings),indent=2)+'\n')
    tex = r'''\paragraph{Higher-accuracy crossover search at width 16 and depth 8.}
We extend the comparison to output precisions $k=8,12,16$ and counting
tolerances $\epsilon=0.2,0.1,0.05,0.01$, retaining $\delta=0.2$.
Every setting receives one screening trial with a 45-second deadline.
Each completed setting then receives five fresh-seed validation trials;
screening estimates are excluded from the reported RMSE. Settings with
incomplete validation receive no RMSE estimate. Plain MC uses eleven
independent trials at each of $N=2^{18},2^{20},2^{22},2^{24}$ samples.
For this family the exact grid mean is $3/8-15/(32\cdot2^k)$ for $k\geq4$;
increasing precision reduces floor bias but not randomized counting error.
'''
    tex += '\n' + conclusion.replace('%', r'\%') + '\n\n'
    tex += example.replace('%', r'\%').replace('ε', r'$\epsilon$') + '\n'
    tex += r'''These measurements describe a finite search and do not rule out
a crossover at untested tolerances or longer runtimes. Timeout records
provide no accuracy measurement.
\begin{figure}[htbp]
\centering
\includegraphics[width=\linewidth]{high_accuracy_comparison.pdf}
\caption{Higher-accuracy comparison on the width-16, depth-8 network.
The left panel uses only validation trials; ApproxMC error bars are
descriptive bootstrap intervals. The right panel includes every screening
setting, with timeout bars showing deadline bounds rather than completed
runtimes.}
\label{fig:high-accuracy-search}
\end{figure}
'''
    args=metadata['arguments']
    if (args['bits']==[8,12,16] and args['epsilons']==[.2,.1,.05,.01]
            and args['timeout']==45 and args['repeats']==5 and args['mc_repeats']==11
            and args['mc_powers']==[18,20,22,24] and args['delta']==.2):
        (ROOT/'high_accuracy_results.tex').write_text(tex)
    print(conclusion)
    print(example)


if __name__=='__main__':
    main()
