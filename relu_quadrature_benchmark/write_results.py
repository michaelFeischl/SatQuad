"""Generate the high-dimensional, relative-error-only numerical report."""
import json
import math
from fractions import Fraction as F
from pathlib import Path

import numpy as np

from plot_size import size_groups


def summary(rows):
    return (float(np.median([float(r['seconds']) for r in rows])),
            float(np.sqrt(np.mean(np.square([float(r['relative_error']) for r in rows])))))


def write_results(suites, directory):
    bump_meta = json.loads((directory / 'bumps_environment.json').read_text())
    size_meta = json.loads((directory / 'size_timings_environment.json').read_text())
    if 'completed_utc' not in size_meta:
        raise ValueError('Size sweep is incomplete')
    groups = size_groups(directory)
    first = next(iter(groups.values()))[0]
    target = float(F(first['relative_tolerance']))
    deadline = float(first['timeout_seconds'])
    k = int(first['k'])
    repeats = size_meta['repeats']
    hardware = size_meta['hardware'].get('chip_type', size_meta['platform'])
    environment = f"{hardware}, Python {size_meta['python']}, NumPy {size_meta['packages']['numpy']}, pyganak {size_meta['packages']['pyganak']}"
    bump_rows = []
    for cases in suites.values():
        for name, methods in cases.items():
            bk = max(methods['SAT'])
            st, se = summary(methods['SAT'][bk])
            n = min(methods['MC'], key=lambda n: abs(math.log(summary(methods['MC'][n])[0]/st)))
            mt, me = summary(methods['MC'][n])
            bump_rows.append((name, bk, st, se, n.bit_length()-1, mt, me))
    size_rows = []
    for h, trials in groups.items():
        row = trials[0]
        good = [r for r in trials if r['status'] == 'ok']
        elapsed = f"{np.median([float(r['seconds']) for r in good]):.3g}" if good else f'>{deadline:g}'
        error = f"{100*float(good[0]['relative_error']):.3f}" if good else '---'
        size_rows.append((h, row['parameters'], row['variables'], row['clauses'], elapsed, error,
                          f'{len(good)}/{len(trials)}'))
    tex = r'''All numerical examples use eight or twelve input dimensions. SAT denotes
uncorrected floor quadrature by one model count; MC denotes uniform Monte
Carlo. Accuracy is reported only as relative error. For a reference $I>0$,
the relative error is $|Q-I|/I$; for repeated MC trials we report
$\sqrt{r^{-1}\sum_i(Q_i-I)^2}/I$.

\subsection{SAT time versus network size at fixed relative accuracy}
We hold the input dimension at $d=8$ and vary a single hidden layer.
For positive integers $n_1,\ldots,n_8$, define
\[
 F_{\boldsymbol n}(x)=\frac18+
 \frac1{16}\sum_{a=1}^{8}\frac1{n_a}
     \sum_{i=0}^{n_a-1}\sigma\!\left(x_a-\frac{2i+1}{2n_a}\right).
\]
Every coordinate contributes, and each added neuron introduces a distinct
breakpoint in its coordinate. There is no padding by unused neurons.
This is a structured additive family, rather than a general random-network
scaling claim. The hidden width is $H=\sum_a n_a$, with $P=10H+1$
weights and biases in the dense representation, of which $3H+1$ are
nonzero. Starting with $n_a=1$, we double the first four coordinate blocks
and then the remaining four, repeatedly. The tested hidden widths are
$8,12,16,24,32,48,64$; all coefficients are dyadic rationals. Their bit
lengths grow logarithmically with the block widths.

The output belongs to $[1/8,3/8)$ and the weight-norm product is
$K_\Phi=1/2$ at every size. Elementary integration gives the exact reference
\[
 I_{\boldsymbol n}=\frac5{24}-\frac1{384}\sum_{a=1}^{8}n_a^{-2}
 \ \geq\ \frac3{16}.
\]
'''
    tex += f'The fixed relative-error target is ${100*target:g}\\%$. We use $m=k={k}$\n'
    tex += r'''at every size, selected before timing from the absolute certificate and
the common lower bound $I\geq3/16$. Specifically,
\[
 \frac{|Q-I|}{I}\leq
 \frac{(1+4/9)2^{-k}}{3/16}
'''
    bound = F(13, 9 * 2**k) / F(3, 16)
    tex += f' = \\frac{{{bound.numerator}}}{{{bound.denominator}}} \\simeq {100*float(bound):.3f}\\% < {100*target:g}\\%.\n\\]\n'
    tex += r'''Thus accuracy is controlled by a certificate, not by selecting successful
trials after observing their errors. The exact integral is used only for
verification, not to compute the SAT estimate or its model count.
The count still ranges over all $2^{8m}$ grid points through the circuit.
'''
    tex += f'\nEach size has {repeats} fresh trials at fixed solver seed zero, run sequentially\n'
    tex += f'in a seeded shuffled order. Each trial has a {deadline:g}-second deadline after\n'
    tex += r'''fixture creation, imports and an untimed solver warm-up. The SAT timer
includes rational normalization, circuit construction, solver setup, clause
transfer, counting and final rational arithmetic. Exact-integral checks,
file I/O and plotting are untimed. A timeout is censored; it is not treated
as a completed solve or assigned an estimated error. Certified bounds are
available for the prescribed grid even when the count is not completed.
'''
    tex += '\nThe measurements used ' + environment.replace('_',r'\_') + '.\n'
    tex += r'''Linear algebra thread limits were one. Metadata, source hashes and the
data hash are in \path{size_timings_environment.json}. Ganak uses its
default probabilistic component cache. Small-grid tests independently
check the eight-dimensional counts and verify the integral formula by
piecewise trapezoidal integration.

The middle panel of Figure~\ref{fig:size} compares measured construction
time with two theoretical growth guides. Applying the same gate construction
to the eight input coordinates, the width bound in
Theorem~\ref{thm:quadrature} gives
\[
 S_w=Lw^2pB,\qquad G_w=S_w\log_2(2+S_w).
\]
Here $L=2$, $w=H$, $p=f=\log_2(16\max_a n_a)$, and
$B=m+2+2(p+\lceil\log_2(H+1)\rceil)$. The common denominator
$2^f$ represents every coefficient exactly; the unit input weights
require numerator $2^f$, so $p=f$ is valid. The logarithmic factor
accounts for gate addresses and variable indices in the bit-operation
construction cost, not the model-counting call.

The proof also gives an architecture-dependent bound by replacing the
coarse connection count $Lw^2$ with the actual number $P$ of weights and
biases. This gives $S_P=PpB$ and $G_P=S_P\log_2(2+S_P)$.
The input and comparison circuits fit within these size bounds. For this
one-hidden-layer architecture $P=10H+1$, so this refinement avoids charging
for nonexistent hidden-to-hidden connections. Both bounds are conservative;
the implementation can simplify zero coefficients and share gates.

Each guide is plotted as $t_0G(H)/G(H_0)$, where $t_0$ is the median
measured construction time at the smallest completed width $H_0$.
This fixes only the vertical normalization, with no fitted exponent.
The curves illustrate theoretical growth and are not numerical upper bounds
on wall seconds or predictions of the solver runtime. Measured construction
also uses the Python implementation's cost model rather than a literal
bit-operation counter. Guide values, bit widths and normalization are
recorded in \path{construction_reference.csv}. Guides extend to timed-out
sizes without asserting a completed construction-time measurement there.

\begin{table}[htbp]
\centering\small
\caption{Fixed relative accuracy in 8D. $H$ is hidden width, $P$ counts all
weights and biases, and $n,M$ are CNF variables and clauses. Times are
medians of completed trials; censored rows show the deadline. Errors are
relative percentages against the exact integral.}
\label{tab:size}
\begin{tabular}{rrrrrrr}
\toprule
$H$ & $P$ & $n$ & $M$ & SAT seconds & error (\%) & completed\\
\midrule
'''
    for h, p, n, m, elapsed, error, complete in size_rows:
        tex += f'{h} & {p} & {n} & {m} & ${elapsed}$ & {error} & {complete}' + r'\\' + '\n'
    tex += r'''\bottomrule
\end{tabular}
\end{table}

\begin{figure}[htbp]
\centering
\includegraphics[width=\linewidth]{size_scaling.png}
\caption{SAT wall time versus network size at fixed certified relative
accuracy (left); measured construction time and normalized theoretical
growth guides $G_w,G_P$ (middle); relative error and its certificate
(right). Upward triangles mark timeouts. Both construction guides are
normalized at the smallest completed size; they are not runtime guarantees.}
\label{fig:size}
\end{figure}

\clearpage
\subsection{SAT versus MC over wall time on 8D and 12D bumps}
The corner bumps are $\sigma(1/2-\sum_{a=1}^{d}x_a)$ in $d=8,12$.
The centered 8D bump is $\sigma(1/4-\sum_{a=1}^{8}|x_a-1/2|)$.
Every coordinate affects the output. The corner network has one hidden
neuron; the centered network has hidden widths 16 and 1.
We retain the preceding uncorrected SAT/MC measurements on these networks.
SAT uses $k=3,4,6,8$ for the 8D corner, $k=2,3,4,5$ for the 12D corner,
and $k=2,3,4,5$ for the centered bump, with three fresh solves per setting.
MC uses eleven independently seeded trials at each budget $N=2^p$,
$p=12,14,16,18,20,22,24,25,26,27$, sampling the full cube.

The independent, untimed reference averages 24 batches of $2^{17}$
uniform points inside the support and multiplies by its known volume
$2^{-d}/d!$. The relative standard error of each reference is below
$0.06\%$. Reference standard errors and MC support-hit counts remain in
\path{bumps_timings.csv}. The sampling of the support is used only for
reference computation. Timed MC includes uniform random generation,
evaluation of an equivalent vectorized network formula, averaging and hit
counting. SAT uses the same end-to-end timer as the size sweep. Imports,
warm-up, reference generation and file I/O are untimed. Trials are
sequential with seeded shuffled schedules. The environment is recorded in
\path{bumps_environment.json}.

Table~\ref{tab:bumps} pairs the highest tested SAT precision with the MC
budget closest in median wall time on a logarithmic scale. These are
actual measured settings, without interpolation. The figure shows every
budget; shading is the interquartile range of MC relative errors, not a
confidence interval for RMSE. All MC trials on the 12D corner returned
zero, hence relative error one. The absolute quadrature certificate alone
does not guarantee small relative error on these tiny-integral examples.

\begin{table}[htbp]
\centering\small
\caption{High-dimensional bump comparison. Errors are relative RMSE in
percent and $N=2^p$ for MC.}
\label{tab:bumps}
\begin{tabular}{lrrrrrr}
\toprule
& \multicolumn{3}{c}{SAT} & \multicolumn{3}{c}{Uniform MC}\\
\cmidrule(lr){2-4}\cmidrule(lr){5-7}
Network & $k$ & seconds & error (\%) & $p$ & seconds & error (\%)\\
\midrule
'''
    for name, bk, st, se, p, mt, me in bump_rows:
        tex += f'{name} & {bk} & {st:.3g} & {100*se:.3g} & {p} & {mt:.3g} & {100*me:.3g}' + r'\\' + '\n'
    tex += r'''\bottomrule
\end{tabular}
\end{table}
\begin{figure}[htbp]
\centering
\includegraphics[width=\linewidth]{bumps_accuracy.png}
\caption{Relative RMSE versus median wall time for uncorrected SAT and
uniform MC. Both axes are logarithmic.}
\end{figure}
\clearpage
'''
    tex += '\\IfFileExists{approxmc_results.tex}{\\input{approxmc_results.tex}}{}\n'
    tex += '\\IfFileExists{counter_mc_results.tex}{\\input{counter_mc_results.tex}}{}\n'
    tex += '\\IfFileExists{high_accuracy_results.tex}{\\input{high_accuracy_results.tex}}{}\n'
    (directory / 'benchmark_results.tex').write_text(tex)
    md = f'''## High-dimensional numerical experiments

The reported experiments use only 8D and 12D networks, and all accuracy plots show **relative error**.

### SAT time versus network size at fixed accuracy

The new 8D family has one hidden layer with H = 8, 12, 16, 24, 32, 48, or 64 neurons. Each coordinate contributes an average of shifted ReLUs at distinct breakpoints. Doubling four coordinate blocks at a time grows the network without adding unused neurons. The dense parameter count is P = 10H + 1 (3H + 1 parameters are nonzero).

The relative-error target is **{100*target:g}% at every size**. Input and output precision stay fixed at m = k = {k}; the uniform certificate is at most {100*float(bound):.3f}%. All integrals are known exactly and stay between 3/16 and 5/24, so output scale stays comparable. This is an additive network family, not a general scaling law for arbitrary architectures. Dyadic coefficient bit lengths grow logarithmically with block widths.

[Runtime and relative accuracy versus network size](size_scaling.png) · [Raw size trials](size_timings.csv) · [Size-run metadata](size_timings_environment.json)

The construction panel adds two theoretical growth guides, both normalized to the median construction time at the smallest completed network:

- The manuscript's width bound: `S_w log2(2 + S_w)`, with `S_w = L w² p B`.
- The architecture-dependent bound: `S_P log2(2 + S_P)`, with `S_P = P p B`, using the actual parameter count instead of the coarse `L w²` connection bound.

Here `L = 2`, `w = H`, `p = log2(16 max(n_a))` is the common fixed-point precision, and `B = m + 2 + 2(p + ceil(log2(H+1)))`. The logarithmic factor accounts for binary gate/variable addresses. The curves show construction-cost growth up to unknown constants; they are neither absolute wall-time bounds nor solver-runtime predictions. No exponent is fitted. [Reference-curve values and normalization](construction_reference.csv).

| Hidden neurons H | Parameters P | CNF variables | CNF clauses | SAT seconds | Relative error (%) | Completed |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
'''
    for row in size_rows:
        md += '| ' + ' | '.join(map(str,row)) + ' |\n'
    md += f'''
Each size has {repeats} fresh sequential trials, shuffled with a fixed schedule seed. Times are medians of completed trials. A `>{deadline:g}` entry means the trials hit the deadline; no completed runtime or measured error is inferred for them. The deadline begins after fixture creation, imports and warm-up. SAT times include normalization, CNF construction, solver setup, clause transfer, counting and rational postprocessing. The CSV also separates construction and counting times. The measured environment was {environment}.

### SAT versus MC over wall time

The retained comparisons are the 8D and 12D corner bumps and the centered 8D bump. [Relative RMSE versus wall time](bumps_accuracy.png) · [Raw trials](bumps_timings.csv) · [Recorded environment](bumps_environment.json) · [Wall-time slopes](convergence_rates.csv)

The table pairs the highest tested SAT precision with the MC budget closest in median wall time. Errors are relative RMSE in percent; times are actual measured settings.

| Network | SAT k | SAT seconds | SAT error (%) | MC samples | MC seconds | MC error (%) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
'''
    for name, bk, st, se, p, mt, me in bump_rows:
        md += f'| {name} | {bk} | {st:.3g} | {100*se:.3g} | 2^{p} | {mt:.3g} | {100*me:.3g} |\n'
    md += '''
Each setting has three SAT solves or eleven independently seeded MC trials. MC draws from the full cube; reference computation uses 24 × 2^17 support points weighted by the known support volume, outside the timers. The plot shows relative RMSE and the middle 50% of MC relative errors. MC timing includes sampling, vectorized evaluation, reduction and hit counting. The 12D no-hit regime gives 100% relative error, rather than evidence of a general convergence rate.

### Reproduce

```sh
python3.12 -m venv .venv312
.venv312/bin/python -m pip install pyganak==2.9.0 numpy==2.5.5 matplotlib==3.11.2
.venv312/bin/python -m unittest -v test_relu_quadrature test_benchmark_size
.venv312/bin/python run_benchmarks.py
latexmk -pdf -synctex=1 -outdir=out relu_quadrature.tex
```

`run_benchmarks.py` runs only the high-dimensional bump comparisons and the fixed-accuracy size sweep, then regenerates the report. To rerun only the size sweep, use `python benchmark_size.py`, followed by `python plot_comparison.py`. Size options include `--relative-tolerance`, `--levels`, `--repeats` and `--timeout`. Low-dimensional inputs and historical 1D data are retained solely under `tests/fixtures` for independent regression checks; they are not reported benchmarks.
'''
    readme = directory / 'README.md'
    prefix = readme.read_text().split('## High-dimensional numerical experiments',1)[0].split('## SAT versus Monte Carlo',1)[0]
    readme.write_text(prefix + md)
