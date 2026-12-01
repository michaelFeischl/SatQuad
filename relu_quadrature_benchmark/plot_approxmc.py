"""Plot ApproxMC width/depth timings; generate CSV and HTML result summaries."""
import argparse
import csv
import html
import json
import math
import os
from collections import defaultdict
from pathlib import Path
from statistics import median

os.environ.setdefault('MPLCONFIGDIR', '/tmp/relu-quadrature-matplotlib')
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter, LogLocator, NullFormatter


def summarize(path):
    groups = defaultdict(list)
    with path.open() as source:
        for row in csv.DictReader(source):
            groups[(int(row['width']), int(row['depth']), int(row['k']),
                    row['method'], float(row['epsilon']))].append(row)
    summaries = []
    for (width, depth, k, method, epsilon), rows in sorted(groups.items()):
        ok = [r for r in rows if r['status'] == 'ok']
        summaries.append(dict(width=width, depth=depth, k=k, method=method, epsilon=epsilon,
            completed=len(ok), trials=len(rows), deadline_seconds=float(rows[0]['timeout_seconds']),
            median_seconds=median(float(r['seconds']) for r in ok) if ok else '',
            median_build_seconds=median(float(r['build_seconds']) for r in rows if r['build_seconds'])
                if any(r['build_seconds'] for r in rows) else '',
            median_count_seconds=median(float(r['count_seconds']) for r in ok) if ok else '',
            relative_rmse=math.sqrt(sum(float(r['relative_error'])**2 for r in ok)/len(ok)) if ok else '',
            count_relative_rmse=math.sqrt(sum(float(r['relative_count_error'])**2 for r in ok)/len(ok)) if ok else '',
            quadrature_relative_error=float(rows[0]['quadrature_relative_error'])))
    return summaries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, default=Path(__file__).with_name('approxmc_timings.csv'))
    args = parser.parse_args()
    rows = summarize(args.input)
    metadata = json.loads(args.input.with_name(args.input.stem+'_environment.json').read_text())
    repeats = metadata['arguments']['repeats']
    delta = metadata['arguments']['delta']
    findings = []
    for width, depth, epsilon in ((16, 1, .4), (16, 8, .4), (128, 1, .8)):
        approximate = next((r for r in rows if (r['width'], r['depth'], r['k'],
            r['method'], r['epsilon']) == (width, depth, 6, 'approxmc', epsilon)), None)
        exact = next((r for r in rows if (r['width'], r['depth'], r['k'],
            r['method']) == (width, depth, 6, 'ganak')), None)
        if not approximate or not exact or approximate['completed'] != repeats:
            continue
        finding = (f'Width {width}, depth {depth}, k=6: ApproxMC at epsilon={epsilon:g} '
                   f'took {approximate["median_seconds"]:.3f} seconds (median), with '
                   f'{100*approximate["relative_rmse"]:.2f}% relative RMSE.')
        if exact['completed'] == repeats:
            finding += (f' Ganak took {exact["median_seconds"]:.3f} seconds with '
                        f'{100*exact["relative_rmse"]:.2f}% relative error, giving '
                        f'{exact["median_seconds"]/approximate["median_seconds"]:.1f} times '
                        'speedup at the measured accuracies.')
        elif exact['completed'] == 0 and exact['trials'] == repeats:
            finding += f' All {repeats} Ganak trials exceeded {exact["deadline_seconds"]:g} seconds.'
        findings.append(finding)
    prefix = args.input.with_name(args.input.stem.replace('_timings', '') + '_scaling')
    summary = args.input.with_name(args.input.stem.replace('_timings', '') + '_summary.csv')
    with summary.open('w', newline='') as out:
        writer = csv.DictWriter(out, list(rows[0]), lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
    settings = sorted({(r['method'], r['epsilon'], r['k']) for r in rows})
    colors = {'ganak': '#333333', 'approxmc': '#1879b8'}
    epsilons = sorted({r['epsilon'] for r in rows if r['method'] == 'approxmc'})
    markers = ['o', 's', '^', 'v']
    bits = sorted({r['k'] for r in rows})
    fig, axes = plt.subplots(2, 3, figsize=(15, 8.4))
    base = min(r['width'] for r in rows if r['depth'] > 1) if any(r['depth'] > 1 for r in rows) else min(r['width'] for r in rows)
    for rowindex, (axis, subset, title) in enumerate([
            ('width', [r for r in rows if r['depth'] == 1], 'Width sweep · one hidden layer'),
            ('depth', [r for r in rows if r['width'] == base], f'Depth sweep · width {base}')]):
        for method, epsilon, k in settings:
            group = sorted([r for r in subset if (r['method'],r['epsilon'],r['k']) == (method,epsilon,k)], key=lambda r: r[axis])
            if not group:
                continue
            color = colors[method] if method == 'ganak' else ['#1879b8','#d87417','#8f57a6'][epsilons.index(epsilon)%3]
            style = dict(color=color, marker=markers[bits.index(k)%4], linestyle='-' if bits.index(k)%2 == 0 else '--', linewidth=1.5, markersize=5)
            label = f'{"Ganak" if method == "ganak" else f"ApproxMC ε={epsilon:g}"}, k={k}'
            complete = [r for r in group if r['completed'] == r['trials']]
            # Never connect through censored settings or plot their conditional
            # completed-run RMSE as if it described all repeated trials.
            xs = [r[axis] for r in group]
            axes[rowindex,0].plot(xs, [r['median_seconds'] if r in complete else math.nan for r in group], label=label, **style)
            axes[rowindex,1].plot(xs, [100*r['relative_rmse'] if r in complete else math.nan for r in group], **style)
            for r in group:
                if r not in complete:
                    axes[rowindex,0].scatter(r[axis], r['deadline_seconds'], color=color, marker='x', s=40)
            if complete:
                axes[rowindex,2].plot([r['median_seconds'] for r in complete], [100*r['relative_rmse'] for r in complete], **(style | dict(linestyle='None')))
                for r in complete:
                    axes[rowindex,2].annotate(str(r[axis]), (r['median_seconds'],100*r['relative_rmse']), xytext=(3,4), textcoords='offset points', fontsize=7, color=color)
        reference = subset[0]['deadline_seconds']
        axes[rowindex,0].axhline(reference, color='#999999', linewidth=.7, linestyle=':')
        for k in bits:
            sample = next(r for r in subset if r['k'] == k)
            axes[rowindex,1].axhline(100*sample['quadrature_relative_error'], color='#bbbbbb', linewidth=.7, linestyle=':')
        for column in (0,1):
            axes[rowindex,column].set_xscale('log', base=2)
            axes[rowindex,column].set_xticks(sorted({r[axis] for r in subset}), [str(v) for v in sorted({r[axis] for r in subset})])
            axes[rowindex,column].set_xlabel('Hidden width' if axis == 'width' else 'Hidden layers')
        axes[rowindex,0].set_yscale('log')
        axes[rowindex,2].set_xscale('log')
        for log_axis in (axes[rowindex,0].yaxis, axes[rowindex,2].xaxis):
            log_axis.set_major_locator(LogLocator(base=10, subs=(1, 2, 5)))
            log_axis.set_major_formatter(FuncFormatter(lambda value, position: f'{value:g}'))
            log_axis.set_minor_formatter(NullFormatter())
        axes[rowindex,2].set_xlabel('Median total seconds')
        axes[rowindex,0].set_ylabel('Median total seconds')
        axes[rowindex,1].set_ylabel('Relative RMSE (%)')
        axes[rowindex,2].set_ylabel('Relative RMSE (%)')
        for ax in axes[rowindex]:
            ax.grid(alpha=.18)
        axes[rowindex,0].set_title(title)
        axes[rowindex,1].set_title('Accuracy against exact integral 3/8')
        axes[rowindex,2].set_title(f'Time vs accuracy · labels = {axis}')
    handles, labels = axes[0,0].get_legend_handles_labels()
    fig.legend(handles, labels, loc='upper center', bbox_to_anchor=(.5,.96), ncol=3, frameon=False)
    fig.suptitle('Approximate model counting on wider and deeper ReLU networks', fontsize=16, y=.995)
    fig.text(.5,.015, '× = at least one timeout; no runtime or RMSE inferred for incomplete groups. Dotted accuracy lines = exact-count quadrature error.', ha='center', fontsize=9)
    fig.subplots_adjust(left=.065, right=.98, bottom=.10, top=.81, hspace=.42, wspace=.27)
    fig.savefig(prefix.with_suffix('.png'), dpi=180)
    fig.savefig(prefix.with_suffix('.pdf'))
    plt.close(fig)
    table = ''
    for r in rows:
        time = f'{r["median_seconds"]:.3f}' if r['completed'] else '—'
        error = f'{100*r["relative_rmse"]:.2f}' if r['completed'] else '—'
        table += '<tr>' + ''.join(f'<td>{html.escape(str(v))}</td>' for v in (r['width'],r['depth'],r['k'],r['method'],r['epsilon'],f'{r["completed"]}/{r["trials"]}',time,error)) + '</tr>\n'
    report = f'''<!doctype html><html lang="en"><meta charset="utf-8"><title>ApproxMC width/depth experiment</title>
<style>body{{font:16px system-ui;max-width:1200px;margin:40px auto;padding:0 20px;color:#182431}}img{{width:100%}}table{{border-collapse:collapse;width:100%}}td,th{{padding:7px;border-bottom:1px solid #ddd;text-align:right}}p{{line-height:1.6}}</style>
<h1>ApproxMC: time versus accuracy on wider and deeper networks</h1>
<p>Eight input dimensions; widths {', '.join(map(str,sorted({r['width'] for r in rows})))};
up to {max(r['depth'] for r in rows)} nonlinear hidden layers. The output is
F(x)=1/8 + (1/16)∑ᵢ Tₙᵈ(xᵢ), where Tₙ is a triangular wave with n=width/16 peaks.
Each composition preserves the uniform distribution, so the integral is exactly 3/8
and the output range stays [1/8,5/8]. All layers change the function; there is no identity padding.
The family is separable and structured; this is not a scaling law for arbitrary dense networks.</p>
<p>Input precision m=k+depth·log₂(width/8) resolves every fold. The exact discretized
reference uses integer convolution, computed outside the timers. Increasing width/depth
also increases required input precision; runtime measures this combined cost.
ApproxMC uses XOR hashing on the input and threshold bits with unique gate extensions.
Its ε parameter controls a multiplicative count tolerance, not total integration error;
δ={delta:g} gives per-call confidence {100*(1-delta):g}%. Ganak uses its default probabilistic cache.
See <a href="https://github.com/meelgroup/approxmc">ApproxMC documentation</a>.</p>
<p>Fresh workers run sequentially in a seeded shuffled order. Timings include compilation,
solver initialization, clause transfer, counting and postprocessing, after imports and warmup.
{repeats} repeats estimate empirical RMSE; they do not validate the nominal confidence level.
Timeouts are censored. Table statistics use completed trials only and must be read with
completion counts; plots omit groups with any timeout. Gray accuracy lines show exact-count
quadrature bias. Incomplete groups provide no overall accuracy estimate.</p>
{''.join('<p>'+html.escape(finding)+'</p>' for finding in findings)}
<img src="{prefix.name}.png" alt="Runtime and relative RMSE versus width and depth">
<p><a href="{args.input.name}">Raw trials</a> · <a href="{summary.name}">Summary CSV</a> ·
<a href="{args.input.stem}_environment.json">Environment and source hashes</a></p>
<table><thead><tr><th>Width</th><th>Depth</th><th>k</th><th>Counter</th><th>ε</th><th>Completed</th><th>Median s</th><th>RMSE %</th></tr></thead><tbody>{table}</tbody></table></html>'''
    prefix.with_name(prefix.stem.replace('_scaling','_report')).with_suffix('.html').write_text(report)
    tex = r'''\paragraph{Approximate model counting on wider and deeper networks.}
We additionally replace GANAK by ApproxMC (\texttt{pyapproxmc} 4.4.1),
which uses randomized XOR hashing to estimate the model count.
This differs from uniform Monte Carlo evaluation of the integrand.
The eight-dimensional test family is
\[
 F_{w,D}(x)=\frac18+\frac1{16}\sum_{i=1}^{8}T_{w/16}^{\circ D}(x_i),
 \qquad
 T_n(t)=2n\sigma(t)+4n\sum_{j=1}^{2n-1}(-1)^j\sigma(t-j/(2n)).
\]
The triangular wave preserves the uniform distribution, so every network
has integral $3/8$ and range $[1/8,5/8]$. Depth introduces additional
oscillations, rather than identity layers. This separable family is
structured and does not establish a scaling law for general dense networks.
We sweep hidden width $w=16,32,64,128$ at depth one and hidden depth
$D=1,2,4,8$ at width 16. With output precision $k=4,6$, we use
$m=k+D\log_2(w/8)$ input bits to resolve every fold; thus network growth
also increases input precision. Integer convolution of the one-coordinate
grid distributions gives an independent exact discretized reference.

ApproxMC uses $\epsilon=0.8,0.4$ and $\delta=0.2$. Its multiplicative
count interval has per-call confidence $1-\delta$; this is not a
deterministic integration-error bound. Input and threshold bits form
the hashing support, since all gate variables have unique extensions.
We record both total integration error and error against the exact grid
mean, separating counting error from discretization bias.
Three fresh sequential trials per setting are shuffled with a fixed seed.
The ten-second deadline and total timer start after fixture creation,
imports and warmup; construction, solver setup, clause transfer, counting
and postprocessing are included. GANAK retains its default probabilistic
component cache. Timeouts are censored, and no accuracy is assigned to them.
Three repeats provide descriptive RMSE, not a check of the nominal
confidence guarantee.
\begin{figure}[htbp]
\centering
\includegraphics[width=\linewidth]{approxmc_scaling.pdf}
\caption{ApproxMC versus GANAK on wider and deeper networks. Runtime and
relative RMSE are shown only for settings completing all three trials.
Crosses denote settings with at least one ten-second timeout; dotted
accuracy lines show exact-count quadrature bias.}
\label{fig:approxmc-scaling}
\end{figure}
'''
    # The manuscript fragment describes the recorded standard sweep only.
    standard = (metadata['arguments']['widths'] == [16,32,64,128]
                and metadata['arguments']['depths'] == [1,2,4,8]
                and metadata['arguments']['base_width'] == 16
                and metadata['arguments']['bits'] == [4,6]
                and metadata['arguments']['epsilons'] == [0.8,0.4]
                and repeats == 3 and delta == .2
                and metadata['arguments']['timeout'] == 10)
    if standard and args.input.name == 'approxmc_timings.csv':
        sentences = '\n\n'.join(s.replace('%', r'\%') for s in findings)
        tex = tex.replace(r'\begin{figure}', sentences+'\n'+r'\begin{figure}', 1)
        args.input.with_name('approxmc_results.tex').write_text(tex)
    print(prefix.with_suffix('.png'))
    print(summary)


if __name__ == '__main__':
    main()
