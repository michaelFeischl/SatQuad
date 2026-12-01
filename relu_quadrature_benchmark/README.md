# ReLU quadrature by model counting

The Python module integrates a scalar-valued feedforward ReLU network on `[0,1)^d` using one ordinary, unweighted model count. It infers the input dimension from the first weight matrix. It assumes the network's output belongs to `[0,1)` throughout the cube. Hidden layers use ReLU and the final layer is affine. The module builds the counting formula directly from the weights, without sampling or enumerating the grid.

## Run a network

Use Python 3.12 for the supplied Ganak installation. The default backend is Ganak. Install its Python binding and run the supplied 8D corner-bump example.

```sh
python -m pip install pyganak==2.9.0
python relu_quadrature.py examples/corner8d.json -k 6
```

There is one matrix and one bias vector per layer. Matrix rows correspond to neurons and columns to inputs. For example, the following network computes `ReLU(1/2 - x1 - ... - x8)`.

```json
{"weights": [[[-1, -1, -1, -1, -1, -1, -1, -1]], [[1]]], "biases": [["1/2"], [0]]}
```

Integers, decimal numbers and rational strings are supported. JSON decimal tokens are parsed exactly. In the Python API, floating-point weights are interpreted as their displayed decimal values. Supply `Fraction.from_float(value)` to use the exact binary floating-point value. All network arithmetic after input conversion is rational.

```python
from relu_quadrature import approximate

result = approximate(weights=[[[-1] * 8], [[1]]], biases=[["1/2"], [0]], k=6)
print(result.estimate, result.error_bound)  # exact Fraction objects
```

The result includes the count, the actual input and output precision, the number of variables and clauses, and measured construction, counting and total time. The reported error bound is an absolute quadrature bound assuming the returned count is correct.

## Use a different counter

A Python callback receives an object with `nvars`, `clauses` (signed DIMACS literals), and `write_dimacs(path)`. It must return the exact integer count over **all** declared variables. For a command-line counter, the standard library adapter writes a temporary DIMACS file and extracts the count from stdout. For example, an installed Ganak command-line binary can run in non-probabilistic mode.

```sh
python relu_quadrature.py examples/corner8d.json -k 6 --counter 'ganak --prob 0 {cnf}'
```

Set `--count-regex` for a different output format. The regex has one capture group for the decimal integer. Use `{out}` for counters that write the result to a file. Command templates are split into arguments and executed without a shell. Use `--success-codes` for tools with nonzero success statuses and `--timeout` to set a limit in seconds. The following is an adapter template using a hypothetical executable.

```sh
python relu_quadrature.py examples/corner8d.json -k 8 \
  --counter 'my-counter --input {cnf} --output {out}' --count-regex '^models = ([0-9]+)$'
```

To write the CNF alone and use your own workflow, run

```sh
python relu_quadrature.py examples/corner8d.json -k 6 --emit-cnf corner8d.cnf
```

The Python binding uses `pyganak.Counter(seed=0)`. The Ganak project documents probabilistic component caching as its default and provides the command-line flag `--prob 0` for deterministic counting. Independent small-grid tests check the counts against direct enumeration. [Ganak documentation](https://github.com/meelgroup/ganak#probabilistic-counting)

## Approximation and precision

Each of the d input coordinates receives m independent bits. The free bits encode a tensor-grid index j and one k-bit threshold t. The default circuit asserts t < floor(2^k F(j/2^m)). Each input and threshold uniquely determine the gate variables, so the model count C equals the sum of the quantized outputs over all 2^(dm) grid vertices. The uncorrected estimate is C/2^(dm+k), with no additive correction. It represents zero exactly. Signed integer bounds determine each arithmetic word width and each clause has at most three literals.

Optional nearest quantization is available through `--rounding nearest` or `approximate(..., rounding="nearest")`; the benchmarks use the default `floor` mode. Its circuit counts t < floor(2^k F(j/2^m) + 1/2), including ties rounded upward. The estimate is C/2^(dm+k). Both modes preserve zero. Floor quantization has pointwise error less than 2^(-k), and nearest quantization has error at most 2^(-k-1). The former `midpoint` mode is removed.

Let K be the product of the maximum absolute row sums of the weight matrices and R the product of (hidden width + 1) over the hidden layers. The default floor mode has certified absolute error at most

```text
min(K d/(d+1), d R) · 2^(-m) + 2^(-k).
```

For the first term, K bounds the Lipschitz constant in the maximum norm. A uniform point in a cell of side h has mean maximum distance hd/(d+1) from its lower corner. For the alternative bound, restrict the network to an axis-parallel line. The restriction has at most R affine pieces and variation at most R under the output-range promise. Its left-rule error is at most Rh. Replacing one coordinate integral at a time by its grid average gives dRh. The default keeps the smallest m ≥ k with grid error at most 2^(-k-1), giving total error at most (3/2)·2^(-k). To certify tolerance ε, take k = ceil(log2(3/(2ε))); in particular, k = r+1 suffices for tolerance 2^(-r). Nearest mode retains the half-step quantization bound. The `--input-bits` option overrides m and reports the corresponding bound.

The sibling Lean development still formalizes the original corrected estimator; this revision updates the manuscript and Python implementation and experiments.

## Squared L2 norm and parameter gradient

`relu_l2_gradient.py` extends the counting algorithm to the loss

```text
J(θ) = ∫_[0,1)^d F_θ(x)^2 dx,
∂J/∂θ_p = ∫_[0,1)^d 2 F_θ(x) ∂F_θ(x)/∂θ_p dx.
```

The parameters are every weight and bias, including zero-valued ones. The network remains scalar-valued, with hidden ReLUs and an affine output, but **the output may be negative or exceed one**. Rational interval analysis supplies all range bounds automatically. The implementation uses exact rational arithmetic and Boolean circuits, without sampling, finite differences, or enumeration of the tensor grid.

```python
from fractions import Fraction
from relu_l2_gradient import Parameter, squared_l2_gradient

# F(x) = 1/4 + ReLU(x - 1/2).
weights = [[[1]], [[1]]]
biases = [[Fraction(-1, 2)], [Fraction(1, 4)]]
result = squared_l2_gradient(weights, biases, k=8, input_bits=5)
print(result.squared_norm.estimate, result.squared_norm.error_bound)
print(result.weight_gradient)   # Same shape as weights; exact Fraction estimates.
print(result.bias_gradient)     # Same shape as biases.

# Compute only the output bias derivative; the norm is still included.
partial = squared_l2_gradient(weights, biases, k=8, input_bits=5,
                              selected=[Parameter(layer=1, row=0)])
# Parameter(layer, row, column) selects a weight; column=None selects a bias.
# Unrequested entries in the shaped gradient arrays are None.
```

For this example the continuous norm squared is `1/6`. The exact continuous weight derivatives are `19/48` and `7/48`; the corresponding bias derivatives are `1/2` and `3/4`. The returned values approximate these integrals on the specified grid. Each `result.components` entry identifies its parameter and gives the estimate, separate grid and quantization bounds, model count, CNF size, and timing.

```sh
.venv312/bin/python relu_l2_gradient.py examples/l2_kink.json -k 8 --input-bits 5
.venv312/bin/python relu_l2_gradient.py examples/l2_kink.json -k 8 --input-bits 5 \
  --parameter bias:1:0
.venv312/bin/python -m unittest -v test_relu_l2_gradient
```

`--parameter weight:L:ROW:COLUMN` and `--parameter bias:L:ROW` use zero-based indices and can be repeated. The API accepts the existing exact `counter(cnf)` callback; the CLI also supports `--counter`, `--count-regex`, `--timeout`, and `--success-codes` as in the original integrator. Ganak remains the default. The stated certificates assume correct integer counts. An approximate counter would need an additional error analysis, especially because signed estimates subtract a known offset.

### Circuit and counting semantics

The shared circuit computes all forward activations and reverse loss adjoints. With `a_0=x`, `z_l=W_l a_(l-1)+b_l`, and `F=z_L`, it computes

```text
λ_L = 2F,
λ_l = 1_{z_l > 0} ⊙ (W_(l+1)^T λ_(l+1)),
g_(b_l,i) = λ_l,i,
g_(W_l,ij) = λ_l,i · a_(l-1),j.
```

Signed integer multiplication gates form the squared output and the weight derivatives; bias derivatives directly use the loss adjoints. Thus differentiation happens **before output quantization**. These are integrals of the continuous-network derivatives, not derivatives of the staircase-valued quantized loss.

For a signed component `g=U/D` with certified `|g|≤B`, set `M=ceil(2^k B)`. A threshold word counts

```text
t < floor(2^k g(x)) + M
  ⇔ 2^k U - D t + D(M-1) ≥ 0.
```

Its bit width accommodates the entire range through `2M`. Every input and threshold assignment has a unique extension to the arithmetic gates, so its unweighted count `C` yields `(C/2^(dm) − M)/2^k`. The norm query uses `M=0`, since `F²≥0`. Each query has its own threshold variables and an independent copy of the shared circuit; unused input coordinates still contribute their full grid multiplicity. `compile_l2_gradient(...).problem(parameter)` exposes individual CNFs and decoding when needed (`parameter=None` selects the squared norm).

There is one counter call for the squared norm and one per requested parameter, except integrands proved constant by circuit simplification or identically zero by interval analysis. The forward and reverse circuits are built once; each query adds its own product and threshold comparison. Requesting the full gradient of a large network can therefore require many solves; `selected` supports partial gradients.

### Kinks and error certificates

The convention is **ReLU′(0)=0**. If hidden preactivations are nonzero almost everywhere in the input cube, differentiation under the integral gives the classical parameter gradient above. This sufficient condition is stated in the result and is not automatically checked. At degenerate parameters the API instead returns the integrated backpropagation field with the stated zero-at-zero convention; a classical gradient may not exist. For example, `F_b(x)=1+ReLU(b)` has a nondifferentiable squared norm at `b=0`, where the selected field is zero. The error certificates always concern the integrated selected field.

Gradient integrands may jump across activation boundaries, so the original network Lipschitz certificate cannot be reused. Let `R=product(hidden_width+1)`. On any coordinate line there are at most `R` affine activation regions. A gradient component is quadratic on each open region. If `|g|≤B`, its variation within a region is at most `4B`; boundary and endpoint values, including the zero-at-zero convention, give total variation at most `8BR`. The left-grid error is therefore at most `8dBR·2^(-m)` by telescoping the coordinate quadratures. For the continuous, nonnegative squared output bounded by `B_J`, the corresponding bound is `2dB_JR·2^(-m)`. Floor quantization adds at most `2^(-k)` to either bound. The bounds are deliberately conservative.

By default, the compiler chooses `m≥k` making the grid term at most `2^(-k-1)` for every requested quantity, so each absolute certificate is at most `(3/2)·2^(-k)`. For large/deep networks this may require many input bits. Passing positive `input_bits` overrides that choice and returns the actual, possibly looser certificate. Input and output precisions can be chosen independently.

## Approximate model counting on wider and deeper networks

The additional experiment uses **ApproxMC** (`pyapproxmc==4.4.1`) and compares it with Ganak on the same CNFs. ApproxMC uses randomized XOR hashing, rather than uniform Monte Carlo sampling of network inputs. Its tolerance ε controls a multiplicative factor `1+ε` around the exact model count with per-call probability at least `1−δ`; it is not a bound on total integration error. [ApproxMC documentation](https://github.com/meelgroup/approxmc).

[Three-method time–accuracy comparison](counter_mc_comparison.png) · [MC comparison report](counter_mc_report.html) · [Counter scaling plots](approxmc_scaling.png) · [Full report and tables](approxmc_report.html) · [Raw trials](approxmc_timings.csv) · [Summary](approxmc_summary.csv) · [Environment](approxmc_timings_environment.json)

The width sweep uses 16, 32, 64, and 128 neurons in one hidden layer; the depth sweep uses 1, 2, 4, and 8 hidden layers of width 16. All networks have eight input dimensions. Each coordinate passes through repeated triangular waves, and the output is `1/8 + sum(T_n^depth(x_i))/16`, where `n=width/16`. Each wave preserves the uniform distribution, giving an **exact integral of 3/8** and output range `[1/8,5/8]` at every size. Increasing depth adds genuine oscillations. This structured, separable family is not a scaling law for arbitrary dense networks.

The experiment varies output precision `k=4,6` and ApproxMC tolerance `ε=0.8,0.4`, with `δ=0.2`. It uses `m=k+depth·log₂(width/8)` input bits per coordinate to resolve the oscillations. Thus increasing width/depth also increases input precision. An independent integer convolution computes the exact quantized grid mean outside the timer, separating discretization bias from approximate counting error. Input and threshold bits form an independent support because the gate variables have unique extensions. ApproxMC hashes this support, preserving the full model count.

There are three fresh sequential trials per setting, in seeded shuffled order, with a **10-second deadline** after imports, fixture creation and warmup. Total time includes CNF construction, solver setup, clause transfer, counting and postprocessing; build and count times are also recorded separately. CSVs retain timeouts with missing estimates rather than invented runtime/error values. Plots show median runtime and relative RMSE only for settings with all trials completed; table summaries identify completion counts. Three repetitions are descriptive, not a validation of the probabilistic confidence guarantee. Ganak retains its default probabilistic component cache.

Plain uniform MC is also run on **the identical networks**, at `N=256,4096,65536,1048576` samples with 11 independent trials per budget. It evaluates the full dense network matrices in batches and includes conversion, RNG setup, sampling, evaluation and averaging in its timer. MC runs sequentially with one numerical-library thread and sample budgets run to completion. Its exact relative RMSE is `1/sqrt(54N)` because the output variance is `1/384`.

**Measured result:** ApproxMC speeds up counting relative to Ganak, but plain MC is much faster and more accurate on this family. For width 16 and depth 8, MC with 4096 samples takes a median **0.00113 s** with **0.210%** relative RMSE; ApproxMC at `k=6, ε=0.4` takes **5.57 s** with **2.17%** relative RMSE. All matching Ganak trials exceed 10 seconds. These are actual tested settings, not a matched-runtime comparison. This broadly supported family is easy for MC, unlike the earlier rare-bump examples. [MC raw trials](plain_mc_timings.csv) · [MC environment](plain_mc_timings_environment.json) · [Combined summary](counter_mc_summary.csv).

Reproduce this experiment independently of the older benchmarks:

```sh
.venv312/bin/python -m pip install pyapproxmc==4.4.1
.venv312/bin/python -m unittest -v test_benchmark_approxmc test_benchmark_plain_mc test_relu_quadrature test_benchmark_size
.venv312/bin/python benchmark_approxmc.py --timeout 10
.venv312/bin/python plot_approxmc.py
.venv312/bin/python benchmark_plain_mc.py
.venv312/bin/python plot_counter_mc.py
```

Use `--widths`, `--depths`, `--base-width`, `--bits`, `--epsilons`, `--delta`, `--repeats`, and `--timeout` for a different sweep. Width divided by eight must be a power of two of at least two. The standalone runner's default deadline is 15 seconds; the recorded run explicitly uses 10. `run_benchmarks.py` continues to run the older experiment suite; the commands above run this additional experiment.

### Focused high-accuracy crossover search

The follow-up holds width 16 and depth 8 fixed and tests `k=8,12,16` against ApproxMC tolerances `ε=0.2,0.1,0.05,0.01`, at `δ=0.2`. Every pair receives one screening trial with a 45-second deadline. Every setting that finishes receives five new, independently seeded validation trials; screening errors are excluded from validation RMSE. Timed-out screens skip validation, and any incomplete validation group has no reported RMSE. Plain MC uses eleven independent trials at each of `N=2^18,2^20,2^22,2^24` samples. All settings and failures remain in the raw data.

**Result:** no crossover was found within this search. The best observed ApproxMC validation RMSE was **0.201718%** at `k=12, ε=0.2`, with median runtime **11.852 s**. Plain MC with 16,777,216 samples achieved **0.002650%** relative RMSE in **3.976 s** (theoretical RMSE 0.003322%). MC was faster and more accurate than all six validated ApproxMC settings. All six screening settings at `ε=0.05` or `0.01` hit the 45-second deadline. There are 86 recorded trials; isolated exact estimates did not persist across seeds.

[High-accuracy comparison](high_accuracy_comparison.png) · [Report](high_accuracy_report.html) · [Raw trials](high_accuracy_timings.csv) · [Validation summary](high_accuracy_summary.csv) · [Protocol and environment](high_accuracy_timings_environment.json)

For `k≥4`, the exact discretized reference is `3/8 − 15/(32·2^k)`. This follows from the uniform distribution of the summed grid indices modulo 16 and avoids exponentially expensive reference convolution at high precision. Tests compare this formula with the independent integer convolution. The reference is used to score errors; neither estimator uses it to improve its estimate.

```sh
.venv312/bin/python benchmark_high_accuracy.py --timeout 45
.venv312/bin/python plot_high_accuracy.py
.venv312/bin/python -m unittest -v test_high_accuracy
```

A crossover requires both lower median total runtime and lower held-out relative RMSE than a tested MC setting. The report also checks whether MC dominates each completed ApproxMC setting and includes MC's theoretical relative RMSE. A finite timeout-limited search cannot exclude a crossover outside the tested settings.

## High-dimensional numerical experiments

The reported experiments use only 8D and 12D networks, and all accuracy plots show **relative error**.

### SAT time versus network size at fixed accuracy

The new 8D family has one hidden layer with H = 8, 12, 16, 24, 32, 48, or 64 neurons. Each coordinate contributes an average of shifted ReLUs at distinct breakpoints. Doubling four coordinate blocks at a time grows the network without adding unused neurons. The dense parameter count is P = 10H + 1 (3H + 1 parameters are nonzero).

The relative-error target is **10% at every size**. Input and output precision stay fixed at m = k = 7; the uniform certificate is at most 6.019%. All integrals are known exactly and stay between 3/16 and 5/24, so output scale stays comparable. This is an additive network family, not a general scaling law for arbitrary architectures. Dyadic coefficient bit lengths grow logarithmically with block widths.

[Runtime and relative accuracy versus network size](size_scaling.png) · [Raw size trials](size_timings.csv) · [Size-run metadata](size_timings_environment.json)

The construction panel adds two theoretical growth guides, both normalized to the median construction time at the smallest completed network:

- The manuscript's width bound: `S_w log2(2 + S_w)`, with `S_w = L w² p B`.
- The architecture-dependent bound: `S_P log2(2 + S_P)`, with `S_P = P p B`, using the actual parameter count instead of the coarse `L w²` connection bound.

Here `L = 2`, `w = H`, `p = log2(16 max(n_a))` is the common fixed-point precision, and `B = m + 2 + 2(p + ceil(log2(H+1)))`. The logarithmic factor accounts for binary gate/variable addresses. The curves show construction-cost growth up to unknown constants; they are neither absolute wall-time bounds nor solver-runtime predictions. No exponent is fitted. [Reference-curve values and normalization](construction_reference.csv).

| Hidden neurons H | Parameters P | CNF variables | CNF clauses | SAT seconds | Relative error (%) | Completed |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 81 | 383 | 1138 | 0.637 | 2.466 | 3/3 |
| 12 | 121 | 622 | 1945 | 2.5 | 2.433 | 3/3 |
| 16 | 161 | 866 | 2769 | 6.35 | 2.343 | 3/3 |
| 24 | 241 | 1323 | 4316 | 12.4 | 2.349 | 3/3 |
| 32 | 321 | 1795 | 5916 | 36.9 | 2.329 | 3/3 |
| 48 | 481 | 2754 | 9168 | >60 | --- | 0/3 |
| 64 | 641 | 3730 | 12480 | >60 | --- | 0/3 |

Each size has 3 fresh sequential trials, shuffled with a fixed schedule seed. Times are medians of completed trials. A `>60` entry means the trials hit the deadline; no completed runtime or measured error is inferred for them. The deadline begins after fixture creation, imports and warm-up. SAT times include normalization, CNF construction, solver setup, clause transfer, counting and rational postprocessing. The CSV also separates construction and counting times. The measured environment was Apple M3, Python 3.12.7, NumPy 2.5.5, pyganak 2.9.0.

### SAT versus MC over wall time

The retained comparisons are the 8D and 12D corner bumps and the centered 8D bump. [Relative RMSE versus wall time](bumps_accuracy.png) · [Raw trials](bumps_timings.csv) · [Recorded environment](bumps_environment.json) · [Wall-time slopes](convergence_rates.csv)

The table pairs the highest tested SAT precision with the MC budget closest in median wall time. Errors are relative RMSE in percent; times are actual measured settings.

| Network | SAT k | SAT seconds | SAT error (%) | MC samples | MC seconds | MC error (%) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Corner bump 8D | 8 | 3.87 | 1.52 | 2^27 | 5.13 | 47.6 |
| Corner bump 12D | 5 | 6.11 | 23.7 | 2^27 | 7.52 | 100 |
| Centered bump 8D | 5 | 5.41 | 46 | 2^27 | 6.01 | 24.3 |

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
