# ReLU quadrature by model counting

The Python module integrates a scalar feedforward ReLU network on `[0,1)` using one ordinary, unweighted model count. It assumes the network's output belongs to `[0,1)` throughout the interval. This range is an input promise. Hidden layers use ReLU and the final layer is affine. The module builds the counting formula directly from the weights, without sampling or enumerating the grid.

## Run a network

Use Python 3.10 or newer. The default backend is Ganak. Install its Python binding and run the supplied hinge example.

```sh
python -m pip install pyganak==2.9.0
python relu_quadrature.py examples/hinge.json -k 10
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

The Python binding uses `pyganak.Counter(seed=0)`. The Ganak project documents probabilistic component caching as its default and provides the command-line flag `--prob 0` for deterministic counting. The benchmark verifies every count independently. [Ganak documentation](https://github.com/meelgroup/ganak#probabilistic-counting)

## Approximation and precision

For input precision m and output precision k, the free bits encode an input integer j in [0, 2^m) and a threshold t in [0, 2^k). The circuit asserts t < floor(2^k F(j/2^m)). Each input and threshold uniquely determine the gate variables, so the model count C equals the sum of these floors over j. For output numerator U with common denominator D, the comparison uses U − (D/2^k)(t+1) ≥ 0; D is always divisible by 2^k. Signed integer bounds determine each arithmetic word width. The encoder uses three clauses per AND gate and four per XOR gate. Each clause contains at most three literals.

The estimate is C/2^(m+k) + 2^(-k-1). Let K be the product of the maximum absolute row sums of the weight matrices and R the product of (hidden width + 1) over the hidden layers. The absolute error is at most min(K/2, R)·2^(-m) + 2^(-k-1). The default chooses the smallest m ≥ k for which this bound is at most 2^(-k). You can set `--input-bits` explicitly and read the resulting bound.

## Reproduce the experiments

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
