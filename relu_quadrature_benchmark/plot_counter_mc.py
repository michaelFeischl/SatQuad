"""Compare Ganak, ApproxMC and plain Monte Carlo on identical architectures."""
import csv
import html
import json
import math
from collections import defaultdict
from pathlib import Path
from statistics import median

from plot_approxmc import summarize
import matplotlib.pyplot as plt
from matplotlib.ticker import NullFormatter

ROOT=Path(__file__).resolve().parent


def mc_summary(path):
    groups=defaultdict(list)
    with path.open() as source:
        for r in csv.DictReader(source):
            groups[int(r['width']),int(r['depth']),int(r['samples'])].append(r)
    return [dict(width=w,depth=d,samples=n,method='mc',completed=len(rs),trials=len(rs),
        median_seconds=median(float(r['seconds']) for r in rs),
        relative_rmse=math.sqrt(sum(float(r['relative_error'])**2 for r in rs)/len(rs)),
        theoretical_relative_rmse=math.sqrt(1/(54*n))) for (w,d,n),rs in sorted(groups.items())]


def main():
    counters=summarize(ROOT/'approxmc_timings.csv')
    mc=mc_summary(ROOT/'plain_mc_timings.csv')
    cases=sorted({(r['width'],r['depth']) for r in counters},key=lambda v:(v[1]!=1,v[0],v[1]))
    fig,axes=plt.subplots(2,4,figsize=(17,8.5),sharex=True,sharey=True)
    colors={.4:'#1879b8',.8:'#d87417'}
    handles={}
    for ax,(width,depth) in zip(axes.flat,cases):
        cr=[r for r in counters if (r['width'],r['depth'])==(width,depth)]
        mr=[r for r in mc if (r['width'],r['depth'])==(width,depth)]
        for method,epsilon in sorted({(r['method'],r['epsilon']) for r in cr}):
            settings=sorted([r for r in cr if (r['method'],r['epsilon'])==(method,epsilon)],key=lambda r:r['k'])
            complete=[r for r in settings if r['completed']==r['trials']]
            color='#333333' if method=='ganak' else colors.get(epsilon,'#9c62a8')
            label='Ganak' if method=='ganak' else f'ApproxMC ε={epsilon:g}'
            line,=ax.plot([r['median_seconds'] if r in complete else math.nan for r in settings],
                [100*r['relative_rmse'] if r in complete else math.nan for r in settings],
                '-',color=color,label=label,linewidth=1.5)
            handles[label]=line
            for r in complete:
                ax.scatter(r['median_seconds'],100*r['relative_rmse'],color=color,
                           marker='o' if r['k']==4 else 's',s=28)
        mr.sort(key=lambda r:r['samples'])
        line,=ax.plot([r['median_seconds'] for r in mr],[100*r['relative_rmse'] for r in mr],
                     's-',color='#26824a',label='Plain MC',markersize=5)
        handles['Plain MC']=line
        line,=ax.plot([r['median_seconds'] for r in mr],[100*r['theoretical_relative_rmse'] for r in mr],
                     '--',color='#81b895',linewidth=1,label='MC theoretical RMSE')
        handles['MC theoretical RMSE']=line
        for r in mr:
            ax.annotate(f'$2^{{{r["samples"].bit_length()-1}}}$',(r['median_seconds'],100*r['relative_rmse']),
                        xytext=(3,5),textcoords='offset points',fontsize=7,color='#26824a')
        ax.axvline(cr[0]['deadline_seconds'],color='#999999',linestyle=':',linewidth=.8)
        counts=[]
        for method in ('ganak','approxmc'):
            rs=[r for r in cr if r['method']==method]
            counts.append(f'{method}: {sum(r["completed"] for r in rs)}/{sum(r["trials"] for r in rs)}')
        ax.set_title(f'Width {width} · depth {depth}\n'+', '.join(counts)+' finished',fontsize=10)
        ax.set_xscale('log')
        ax.set_yscale('log')
        ax.tick_params(axis='x',labelbottom=True)
        ax.yaxis.set_minor_formatter(NullFormatter())
        ax.grid(alpha=.18)
        ax.set_xlabel('Median total seconds')
        ax.set_ylabel('Relative RMSE (%)')
    legend=axes.flat[-1]
    legend.axis('off')
    legend.legend(handles.values(),handles.keys(),loc='upper left',frameon=False,fontsize=11)
    legend.text(.02,.46,'Same 8D networks; exact integral 3/8.\nMC: 11 trials; counters: 3 trials per setting.\n\nDotted line: 10-second counter deadline.\nIncomplete counter groups are omitted.\n\nMC labels: sample counts.\nCounter circles: k=4; squares: k=6.',
                transform=legend.transAxes,fontsize=9,va='top',linespacing=1.3)
    fig.suptitle('Time versus accuracy: approximate counting and plain Monte Carlo',fontsize=17,y=.98)
    fig.subplots_adjust(left=.06,right=.98,bottom=.09,top=.88,wspace=.28,hspace=.42)
    for suffix in ('.png','.pdf'):
        fig.savefig(ROOT/('counter_mc_comparison'+suffix),dpi=180)
    plt.close(fig)
    fields=['width','depth','method','k','epsilon','samples','completed','trials','median_seconds',
            'relative_rmse','theoretical_relative_rmse']
    with (ROOT/'counter_mc_summary.csv').open('w',newline='') as out:
        writer=csv.DictWriter(out,fields,extrasaction='ignore',lineterminator='\n')
        writer.writeheader()
        writer.writerows(counters+mc)
    table=''
    for width,depth in cases:
        m=next(r for r in mc if (r['width'],r['depth'],r['samples'])==(width,depth,4096))
        a=next(r for r in counters if (r['width'],r['depth'],r['k'],r['epsilon'])==(width,depth,6,.4))
        ac=f'{a["median_seconds"]:.3f}' if a['completed']==a['trials'] else 'incomplete'
        ae=f'{100*a["relative_rmse"]:.2f}' if a['completed']==a['trials'] else '—'
        values=(width,depth,f'{m["median_seconds"]:.6f}',f'{100*m["relative_rmse"]:.3f}',ac,ae,f'{a["completed"]}/{a["trials"]}')
        table+='<tr>'+''.join(f'<td>{html.escape(str(v))}</td>' for v in values)+'</tr>\n'
    report='''<!doctype html><html lang="en"><meta charset="utf-8"><title>Counting versus plain MC</title>
<style>body{font:16px system-ui;max-width:1350px;margin:40px auto;padding:0 20px;color:#182431}img{width:100%}p{line-height:1.6}table{border-collapse:collapse;width:100%}td,th{padding:8px;border-bottom:1px solid #ddd;text-align:right}</style>
<h1>Plain Monte Carlo versus approximate model counting</h1>
<p>On this structured triangular-wave family, plain MC achieves much smaller errors in much less time than either counter.
This family has no rare-support difficulty: every output lies between 1/8 and 5/8. ApproxMC speeds up counting relative to Ganak,
but that does not make it the fastest integration method here. The results do not overturn the earlier rare-bump experiment.</p>
<p>All methods integrate identical eight-dimensional networks against the exact reference 3/8.
MC draws independent uniform points in the full cube and evaluates the original dense weight matrices, with ReLU after every hidden layer.
It does not use a triangular-wave shortcut, stratification, or the reference integral in its estimator.
Timing includes array conversion, RNG initialization, sampling, full network evaluation, and averaging.
The rational fixtures and warmup are excluded. All runs are sequential with one numerical-library thread.
MC uses 11 independently seeded trials at each of N=256,4096,65536,1048576 samples; counters use three trials.
The MC sample budgets run to completion without a deadline. Counter trials have a 10-second deadline, and their
plots omit groups with any timeout. Lines connect tested settings, without interpolated equal-time claims.</p>
<p>The exact MC relative RMSE is 1/√(54N), independent of width and depth, since the network output variance is 1/384.
The dashed curve gives this theoretical error at each measured median runtime. Empirical RMSE is computed against the exact integral.
Increasing architecture size makes each MC evaluation more expensive, while counter grid precision also grows to resolve the oscillations.</p>
<img src="counter_mc_comparison.png" alt="Seven time-accuracy comparisons between Ganak, ApproxMC, and plain MC">
<p>The following table compares actual tested settings: MC with 4096 samples and ApproxMC with k=6, ε=0.4, δ=0.2.
These settings are not matched in time or accuracy; the plot shows the full tradeoff.</p>
<table><tr><th>Width</th><th>Depth</th><th>MC median s</th><th>MC RMSE %</th><th>ApproxMC median s</th><th>ApproxMC RMSE %</th><th>ApproxMC completed</th></tr>'''+table+'''</table>
<p><a href="counter_mc_summary.csv">Combined summary</a> · <a href="plain_mc_timings.csv">MC raw trials</a> ·
<a href="plain_mc_timings_environment.json">MC environment</a> · <a href="approxmc_timings.csv">Counter raw trials</a> ·
<a href="approxmc_report.html">Counter width/depth report</a></p></html>'''
    (ROOT/'counter_mc_report.html').write_text(report)
    tex=r'''\paragraph{Comparison with plain Monte Carlo.}
We also apply plain Monte Carlo to the identical eight-dimensional networks,
using $N=2^8,2^{12},2^{16},2^{20}$ independent uniform samples and eleven
independently seeded repetitions per budget. Evaluation uses the full dense
network matrices, without a specialized triangular-wave formula. Timings
include array conversion, random-generator setup, sampling, evaluation and
averaging; rational fixture creation and warmup are excluded. MC sample
budgets run to completion without a deadline.
For this family the output variance is $1/384$, so the theoretical relative
RMSE is $1/\sqrt{54N}$, independent of width and depth. Plain MC is both
faster and more accurate at the measured settings than model counting.
The family has no rare-support difficulty, unlike the earlier bump examples;
ApproxMC's speedup over GANAK therefore does not imply an advantage over MC.
\begin{figure}[htbp]
\centering
\includegraphics[width=\linewidth]{counter_mc_comparison.pdf}
\caption{Measured relative RMSE versus median runtime on identical networks.
MC uses eleven trials per sample budget; counters use three trials per
setting. Incomplete counter settings are omitted. Dashed green curves show
MC's theoretical RMSE at the measured runtimes. Dotted vertical lines mark
the ten-second counter deadline. Labels indicate MC sample counts; counter circles indicate $k=4$
and squares indicate $k=6$.}
\label{fig:counter-mc-comparison}
\end{figure}
'''
    (ROOT/'counter_mc_results.tex').write_text(tex)
    print(ROOT/'counter_mc_report.html')


if __name__=='__main__':
    main()
