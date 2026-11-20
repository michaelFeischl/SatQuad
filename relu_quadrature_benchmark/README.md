# ReLU quadrature by model counting

The Python module integrates a scalar-valued feedforward ReLU network on `[0,1)^d` using one ordinary, unweighted model count. It infers the input dimension from the first weight matrix. It assumes the network's output belongs to `[0,1)` throughout the cube. Hidden layers use ReLU and the final layer is affine. The module builds the counting formula directly from the weights, without sampling or enumerating the grid.

## Run a network

Use Python 3.10 or newer. The default backend is Ganak. Install its Python binding and run the supplied hinge example.

```sh
python -m pip install pyganak==2.9.0
python relu_quadrature.py examples/hinge.json -k 10
python relu_quadrature.py examples/maximum2d.json -k 10
```

There is one matrix and one bias vector per layer. Matrix rows correspond to neurons and columns to inputs. For example, the following network computes `1/8 + ReLU(x - 1/3)/2`.

```json
{"weights": [[[1]], [["1/2"]]], "biases": [["-1/3"], ["1/8"]]}
```

Integers, decimal numbers and rational strings are supported. JSON decimal tokens are parsed exactly. In the Python API, floating-point weights are interpreted as their displayed decimal values. Supply `Fraction.from_float(value)` to use the exact binary floating-point value. All network arithmetic after input conversion is rational.

```python
from relu_quadrature import approximate

result = approximate(weights=[[[1]], [["1/2"]]], biases=[["-1/3"], ["1/8"]], k=10)
print(result.estimate, result.error_bound)  # exact Fraction objects
```

The result includes the count, the actual input and output precision, the number of variables and clauses, and measured construction, counting and total time. The reported error bound is an absolute quadrature bound assuming the returned count is correct.

## Use a different counter

A Python callback receives an object with `nvars`, `clauses` (signed DIMACS literals), and `write_dimacs(path)`. It must return the exact integer count over **all** declared variables. For a command-line counter, the standard library adapter writes a temporary DIMACS file and extracts the count from stdout. For example, an installed Ganak command-line binary can run in non-probabilistic mode.

```sh
python relu_quadrature.py examples/tent.json -k 10 --counter 'ganak --prob 0 {cnf}'
```

Set `--count-regex` for a different output format. The regex has one capture group for the decimal integer. Use `{out}` for counters that write the result to a file. Command templates are split into arguments and executed without a shell. Use `--success-codes` for tools with nonzero success statuses and `--timeout` to set a limit in seconds. The following is an adapter template using a hypothetical executable.

```sh
python relu_quadrature.py examples/ramp.json -k 8 \
  --counter 'my-counter --input {cnf} --output {out}' --count-regex '^models = ([0-9]+)$'
```

To write the CNF alone and use your own workflow, run

```sh
python relu_quadrature.py examples/hinge.json -k 10 --emit-cnf hinge.cnf
```

The Python binding uses `pyganak.Counter(seed=0)`. The Ganak project documents probabilistic component caching as its default and provides the command-line flag `--prob 0` for deterministic counting. The original one-dimensional benchmark independently verifies every count. [Ganak documentation](https://github.com/meelgroup/ganak#probabilistic-counting)

## Approximation and precision

Each of the d input coordinates receives m independent bits. The free bits encode a tensor-grid index j and one k-bit threshold t. The default circuit asserts t < floor(2^k F(j/2^m)). Each input and threshold uniquely determine the gate variables, so the model count C equals the sum of the quantized outputs over all 2^(dm) grid vertices. The estimate is C/2^(dm+k) + 2^(-k-1). Signed integer bounds determine each arithmetic word width and each clause has at most three literals.

Use `--rounding nearest` or `approximate(..., rounding="nearest")` for zero-preserving quantization. Its circuit counts t < floor(2^k F(j/2^m) + 1/2), including ties rounded upward. The estimate is C/2^(dm+k). At a point where F vanishes, the default midpoint rule contributes half an output step and nearest rounding contributes zero. Both have a pointwise quantization error at most 2^(-k-1).

Let K be the product of the maximum absolute row sums of the weight matrices and R the product of (hidden width + 1) over the hidden layers. Both modes have certified absolute error at most

```text
min(K d/(d+1), d R) · 2^(-m) + 2^(-k-1).
```

For the first term, K bounds the Lipschitz constant in the maximum norm. A uniform point in a cell of side h has mean maximum distance hd/(d+1) from its lower corner. For the alternative bound, restrict the network to an axis-parallel line. The restriction has at most R affine pieces and variation at most R under the output-range promise. Its left-rule error is at most Rh. Replacing one coordinate integral at a time by its grid average gives dRh. The default chooses the smallest m ≥ k giving total bound at most 2^(-k). The `--input-bits` option overrides m and reports the corresponding bound.

## SAT versus Monte Carlo on the unit cube

### Error rates as the number of uniform samples grows

Each blue point on a time–accuracy curve uses a different uniform MC sample count, N. Each SAT point uses a different output precision, k. The sample-count figure plots empirical relative root mean square error (RMSE) against N, with 11 independent draws of the full sample set at each budget. The dashed segment shows a 1/√N slope with an arbitrary vertical offset. [Error versus sample count](mc_sample_rates.png) · [Fitted rates for each network and method](convergence_rates.csv)

| Network suite | Sample counts N = 2ᵖ, with p listed below |
| --- | --- |
| 2D and 3D depth/width sweep | 10, 12, 14, 16, 18, 20, 21, 22, 24 |
| Structured 2D networks | 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28 |
| 8D and 12D bumps | 12, 14, 16, 18, 20, 22, 24, 25, 26, 27 |

For each budget, relative RMSE is the square root of the mean squared error against the independent reference, divided by its magnitude. The rate table fits one point per budget by least squares in log–log coordinates. It gives the exponent against N for MC and against median wall seconds for both methods. On a given network, absolute RMSE has the same exponent because its conversion to relative RMSE is a constant factor. The existing time–accuracy plots show median error and the MC interquartile range.

| Network | MC exponent vs. samples | MC exponent vs. seconds | Midpoint SAT exponent vs. seconds |
| --- | ---: | ---: | ---: |
| 3D, one hidden layer of width 4 | −0.49 | −0.55 | −0.72 |
| Oblique hinge | −0.54 | −0.55 | −7.77 |
| Maximum | −0.50 | −0.51 | −2.91 |

Across all eight depth/width cases the fitted sample exponents ranged from −0.55 to −0.47, close to the theoretical −0.5 for independent MC. The wall-time exponents describe only the tested ranges. For example, the six oblique-hinge SAT settings span just 0.066–0.154 s. Its steep fitted slope reflects the large gain in precision over that short interval.

### Where SAT was faster

At high precision, two nonlinear 2D networks with small counting circuits favored SAT. The table gives the fastest **tested** setting whose median absolute error was below the listed tolerance. MC uses optimized NumPy formulas for these networks and draws fresh uniform points. The SAT timings include CNF construction and counting. [Accuracy versus time](structured_accuracy.png) · [Raw trials](structured_timings.csv)

| Network | Absolute tolerance | SAT median (k) | Uniform MC median (samples) | MC time / SAT time |
| --- | ---: | ---: | ---: | ---: |
| ReLU((x + y)/2 − 1/4) | 1.5 × 10⁻⁵ | 0.121 s (12) | 0.864 s (2²⁷) | 7.1× |
| max(x, y) | 1.5 × 10⁻⁵ | 0.133 s (7) | 0.748 s (2²⁷) | 5.6× |
| ReLU((x + y)/2 − 1/4) | 10⁻⁵ | 0.131 s (14) | 0.864 s (2²⁷) | 6.6× |
| max(x, y) | 10⁻⁵ | 0.495 s (8) | 0.748 s (2²⁷) | 1.5× |

The crossover depends on the requested accuracy. On the oblique hinge, 524,288 uniform samples took 3.5 ms with a median absolute error of 1.9 × 10⁻⁴. SAT at k = 8 took 66 ms for an error of 1.8 × 10⁻⁴. Increasing k to 18 gave SAT an error of 1.9 × 10⁻⁷ in 0.15 s. The independent MC reference had standard error 1.3 × 10⁻⁸.

### Depth, width and output scale

The architecture sweep compares one hidden layer of width 2, one of width 4, and three hidden layers of width 2 in both 2D and 3D. At k = 3 through 6, uniform MC gave a better time–accuracy tradeoff on all eight cases. For example, on the 3D width-4 network, SAT at k = 6 took 6.86 s for absolute error 1.18 × 10⁻⁴. MC with 16,384 samples took 0.37 ms for median error 1.06 × 10⁻⁴. [2D curves](cube_accuracy_2d.png) · [3D curves](cube_accuracy_3d.png) · [Raw trials](cube_timings.csv)

Relative error is absolute error divided by the magnitude of the reference integral. Dividing the deep 2D network's output by four reduced the median MC absolute error at 2¹⁸ samples from 3.17 × 10⁻⁵ to 7.92 × 10⁻⁶. The two runs used the same points and both had 0.020% relative error. For midpoint SAT at fixed k = 6, relative error rose from 1.33% to 4.89%. Its output quantization step is fixed in absolute units.

### Bumps with tiny support

The corner bump is ReLU(1/2 − Σ xᵢ). The centered bump is ReLU(1/4 − Σ |xᵢ − 1/2|). Every input coordinate affects the result. The corner network has one hidden neuron. The centered 8D network has hidden widths 16 and 1. Its support lies strictly inside the cube. [Relative error versus time, full range and detail](bumps_accuracy.png) · [Raw trials and hit counts](bumps_timings.csv)

The entries below give median relative error and wall time at one of the ten tested MC budgets. Uniform MC drew 67,108,864 points from the full unit cube per trial at this setting. SAT received only the network.

| Bump | MC reference | Zero-preserving SAT | Uniform MC |
| --- | ---: | ---: | ---: |
| 8D corner | 5.381 × 10⁻⁹ | 7.90% in 1.68 s (k = 6) | 21.8% in 2.54 s |
| 12D corner | 1.960 × 10⁻¹⁴ | 25.6% in 2.70 s (k = 4) | 100% in 3.38 s |
| 8D centered | 2.694 × 10⁻⁹ | 14.1% in 3.25 s (k = 4) | 40.2% in 2.70 s |

All 110 uniform MC trials on the 12D bump missed the support, including all 11 trials at 2²⁷ samples apiece. The support volume is 5.10 × 10⁻¹³, so even at this largest budget the expected number of hits per trial is only 0.000068. The observed sample-rate slope of zero describes this no-hit regime. Returning zero gave 100% relative error in every trial. On the 8D corner and centered bumps the support fraction was 9.69 × 10⁻⁸. With additional time, nearest SAT reached 2.00% relative error on the corner (k = 8, 4.36 s) and 2.92% on the centered bump (k = 5, 5.43 s).

The midpoint estimator adds 2^(-k-1) even when almost every grid output vanishes. On the 12D bump this contribution alone is 0.015625 at k = 5, against a reference integral of 1.96 × 10⁻¹⁴. The zero-preserving nearest mode uses the same grid and one model count. Its relative error can be nonmonotone. For the 12D corner it was 7.7%, 31.1%, 25.6% and 14.9% at k = 2, 3, 4 and 5 respectively. Only the absolute bound is certified.

At 2²⁷ uniform samples, the 11 trials recorded 150 hits in total on each 8D bump. Relative RMSE was 47.6% for the corner (median time 5.06 s) and 24.3% for the centered bump (5.35 s). At comparable wall times nearest SAT had 2.00% and 2.92% relative error, respectively.

### Measurement and reproduction

All new experiments use independent Monte Carlo references. For the 2D/3D architecture sweep, each reference averages 16 independent stratifications of 2¹⁸ equal-volume cells, with one uniform draw per cell. The high-precision 2D runs use 16 × 2²² draws. For rare bumps, the reference samples uniformly **inside** the support and multiplies the sample mean by its known volume. That volume is (1/2)^d / d! for both bump constructions. The reference evaluates the network on 24 independent batches of 2¹⁷ support points. The CSV files report the standard error of the reference from its replicate means. The three bump references have relative standard errors below 0.06%.

Timings are wall seconds on an AMD Ryzen 9 5900X with Python 3.12.8, NumPy 2.1.3 and pyganak 2.9.0. The wall-time plots show median time and median error over 3 fresh solves or 11 independently seeded MC runs per setting. Shading shows the interquartile range of MC errors. Reference generation, plotting and file output are outside the timers. MC timings include random generation and batched evaluation, plus hit counting for bumps. The structured and bump MC baselines use simplified vectorized formulas for the same networks. The architecture sweep uses batched layer evaluation.

```sh
python -m pip install pyganak==2.9.0 numpy matplotlib
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python compare_mc.py
python compare_special.py structured
python compare_special.py bumps
python plot_comparison.py
python -m unittest -v test_relu_quadrature
```

Both comparison scripts accept `--mc-powers` to set the sample counts. For example, `python compare_special.py bumps --mc-powers 16 18 20 --sat-repeats 0 --output bump_mc_only.csv` runs just uniform MC at those three powers of two.

## Reproduce the original one-dimensional experiments

```sh
python -m pip install pyganak==2.9.0 matplotlib
python benchmark.py
python plot_results.py
```

The benchmark runs three networks at k = 4, 6, 8, 10, 12, 14, 16. It makes five fresh Ganak calls per case in shuffled order with a fixed schedule seed, after one untimed import and warm-up. It times normalization, CNF construction, native solver setup, clause transfer, preprocessing, counting, and the final rational arithmetic. JSON input, direct verification, chart generation and disk output are excluded. All runs are sequential. Times are wall-clock measurements on one machine.

| Example | Realization on [0,1) | Exact integral |
| --- | --- | --- |
| Affine ramp | (1 + x)/5 | 3/10 |
| Single hinge | 1/8 + max(0, x − 1/3)/2 | 17/72 |
| Tent | 1/8 + max(0, 1/3 − abs(x − 1/2))/2 | 13/72 |

The exact integrals follow by elementary integration of the affine pieces. For the hinge, the area above the constant is (1/4)(2/3)^2 = 1/9. For the tent it is (1/2)(2/3)(1/6) = 1/18. The direct check sums integer floor values of these three closed-form functions and is independent of the network encoder and counter.

`timings.csv` holds every timing, count, independent count, estimate, exact integral, actual error and certified bound. `precision_vs_time.png` plots the median end-to-end runtime and the measured absolute error. For this run the environment was Python 3.12.14, pyganak 2.9.0, Linux x86-64 on an AMD EPYC 9V74.
