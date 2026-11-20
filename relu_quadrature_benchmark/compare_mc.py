"""Compare model-counting quadrature with iid Monte Carlo on ReLU networks."""
import argparse
import csv
from dataclasses import dataclass
from fractions import Fraction
from math import sqrt
from pathlib import Path
from time import perf_counter

import numpy as np

from relu_quadrature import approximate


BATCH = 32768
CASES = [(1, 2, 1), (1, 4, 1), (3, 2, 1), (3, 2, 4)]


@dataclass
class Network:
    weights: list
    biases: list

    def arrays(self):
        return [(np.asarray(w, dtype=float).T, np.asarray(b, dtype=float))
                for w, b in zip(self.weights, self.biases, strict=True)]


def network(d, depth, width, divisor=1):
    """Signed ridges centered near the cube center, with active ReLU cuts."""
    if d not in (2, 3) or (depth, width) not in ((1, 2), (1, 4), (3, 2)):
        raise ValueError("unsupported architecture for this benchmark fixture")
    signs = [(1, 1, -1), (-1, 1, 1), (1, -1, 1), (-1, -1, -1)]
    rows = [[Fraction(s, 2) for s in direction[:d]] for direction in signs[:width]]
    biases = [[-sum(row) / 2 + Fraction(shift, 16)
               for row, shift in zip(rows, (1, -2, 3, -1))]]
    weights = [rows]
    for _ in range(depth - 1):
        weights.append([[1, Fraction(-1, 2)], [Fraction(-1, 2), 1]])
        biases.append([Fraction(-1, 32), Fraction(1, 32)])
    weights.append([[Fraction(1, 2 * width * divisor)] * width])
    biases.append([Fraction(1, 8 * divisor)])
    return Network(weights, biases)


def evaluate(x, layers):
    for w, b in layers[:-1]:
        x = x @ w + b
        np.maximum(x, 0, out=x)
    w, b = layers[-1]
    return (x @ w + b).ravel()


def monte_carlo(net, d, n, seed):
    """Time weight conversion, random point generation, evaluation and reduction."""
    start = perf_counter()
    rng = np.random.default_rng(seed)
    layers = net.arrays()
    total = 0.0
    for first in range(0, n, BATCH):
        x = rng.random((min(BATCH, n - first), d))
        total += evaluate(x, layers).sum()
    estimate = total / n
    return estimate, perf_counter() - start


def reference(net, d, bits, repeats, seed):
    """Randomized stratified MC with one uniform point per equal-volume cell."""
    per_axis = 1 << (bits // d)
    n = per_axis ** d
    layers = net.arrays()
    means = []
    for child in seed.spawn(repeats):
        rng = np.random.default_rng(child)
        total = 0.0
        for first in range(0, n, BATCH):
            ids = np.arange(first, min(first + BATCH, n))
            x = rng.random((len(ids), d))
            for axis in range(d):
                x[:, axis] += ids % per_axis
                ids //= per_axis
            total += evaluate(x / per_axis, layers).sum()
        means.append(total / n)
    return np.mean(means), np.std(means, ddof=1) / sqrt(repeats), n * repeats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("cube_timings.csv"))
    parser.add_argument("--bits", type=int, nargs="+", default=[3, 4, 5, 6])
    parser.add_argument("--mc-powers", type=int, nargs="+", default=[10, 12, 14, 16, 18, 20, 21, 22, 24],
                        help="draw 2**p independent uniform samples for each listed p")
    parser.add_argument("--sat-repeats", type=int, default=3)
    parser.add_argument("--mc-repeats", type=int, default=11)
    parser.add_argument("--reference-bits", type=int, default=18)
    parser.add_argument("--reference-repeats", type=int, default=16)
    parser.add_argument("--seed", type=int, default=20261120)
    args = parser.parse_args()
    if (min(args.bits) < 1 or min(args.mc_powers) < 0 or args.reference_bits < 0
            or args.mc_repeats < 1 or args.sat_repeats < 0 or args.reference_repeats < 2
            or args.seed < 0):
        parser.error("invalid precision, sample count, repeat count or seed")

    fields = ["dimension", "depth", "width", "output_divisor", "seed", "method",
              "k", "m", "samples", "repeat", "estimate", "seconds", "absolute_error",
              "relative_error", "reference", "reference_se", "reference_samples", "bound"]
    warm = network(2, 1, 2)
    if args.sat_repeats:
        approximate(warm.weights, warm.biases, k=2)
    monte_carlo(warm, 2, BATCH, 0)
    with args.output.open("w", newline="") as f:
        writer = csv.DictWriter(f, fields)
        writer.writeheader()
        for d in (2, 3):
            for depth, width, divisor in CASES:
                net = network(d, depth, width, divisor)
                # Pair scaled copies on the same points, with separate streams
                # for the reference and each timed (sample budget, repeat).
                entropy = [args.seed, d, depth, width]
                ref, se, ref_n = reference(net, d, args.reference_bits, args.reference_repeats,
                                           np.random.SeedSequence([*entropy, 0]))
                case = dict(dimension=d, depth=depth, width=width, output_divisor=divisor,
                            seed=args.seed, reference=ref, reference_se=se, reference_samples=ref_n)
                jobs = [("SAT", k, r) for k in args.bits for r in range(1, args.sat_repeats + 1)]
                jobs += [("MC", p, r) for p in args.mc_powers for r in range(1, args.mc_repeats + 1)]
                np.random.default_rng([*entropy, 2]).shuffle(jobs)
                for method, size, repeat in jobs:
                    if method == "SAT":
                        result = approximate(net.weights, net.biases, size)
                        estimate, seconds = float(result.estimate), result.total_seconds
                        details = dict(k=size, m=result.m, bound=float(result.error_bound))
                    else:
                        n = 1 << size
                        estimate, seconds = monte_carlo(net, d, n, [*entropy, 1, size, repeat])
                        details = dict(samples=n)
                    error = abs(estimate - ref)
                    writer.writerow(dict(**case, **details, method=method, repeat=repeat,
                                         estimate=estimate, seconds=seconds, absolute_error=error,
                                         relative_error=error / abs(ref)))
                    f.flush()
                print(f"d={d}, depth={depth}, width={width}, divisor={divisor}, "
                      f"reference={ref:.9f} (SE {se:.2g})", flush=True)


if __name__ == "__main__":
    main()
