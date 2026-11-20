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
