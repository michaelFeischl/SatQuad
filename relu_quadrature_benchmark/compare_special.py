"""Precision sweep on structured networks and relative accuracy on localized bumps."""
import argparse
import csv
from dataclasses import dataclass
from math import factorial, sqrt
from pathlib import Path
from time import perf_counter

import numpy as np

from compare_mc import BATCH, Network, evaluate, reference
from relu_quadrature import approximate


@dataclass
class Case:
    name: str
    d: int
    net: Network
    bits: tuple
    radius: float = 0
    centered: bool = False

    @property
    def volume(self):
        side = 2 * self.radius if self.centered else self.radius
        return side ** self.d / factorial(self.d)

    def values(self, x):
        # Evaluate equivalent vectorized formulas to give MC a fast baseline.
        if self.name == "Oblique hinge":
            return np.maximum(0, 0.5 * (x[:, 0] + x[:, 1]) - 0.25)
        if self.name == "Maximum":
            return np.maximum(x[:, 0], x[:, 1])
        distance = np.abs(x - 0.5) if self.centered else x
        return np.maximum(0, self.radius - distance.sum(axis=1))

    def support_points(self, rng, n):
        # The first d coordinates of Dirichlet(1,...,1) (d+1 entries)
        # are uniform in the unit simplex. Reflect into uniform orthants
        # for the centered cross-polytope.
        e = rng.standard_exponential((n, self.d + 1))
        x = e[:, :-1] * (self.radius / e.sum(axis=1))[:, None]
        if self.centered:
            x *= 2 * rng.integers(0, 2, size=x.shape, dtype=np.int8) - 1
            x += 0.5
        return x


def bump(d, centered, bits):
    if centered:
        # First hidden layer produces the two signed halves of each |xi-1/2|.
        rows = [[s * int(i == j) for j in range(d)] for i in range(d) for s in (1, -1)]
        net = Network([rows, [[-1] * (2 * d)], [[1]]],
                      [[-s * 0.5 for _ in range(d) for s in (1, -1)], [0.25], [0]])
        return Case(f"Centered bump {d}D", d, net, bits, 0.25, True)
    net = Network([[[-1] * d], [[1]]], [[0.5], [0]])
    return Case(f"Corner bump {d}D", d, net, bits, 0.5)


def timed_mc(case, n, seed):
    start = perf_counter()
    rng = np.random.default_rng(seed)
    total, hits = 0.0, 0
    for first in range(0, n, BATCH):
        size = min(BATCH, n - first)
        x = rng.random((size, case.d))
        y = case.values(x)
        total += y.sum()
        if case.radius:
            hits += np.count_nonzero(y)
    estimate = total / n
    return estimate, perf_counter() - start, hits


def bump_reference(case, seed):
    """Use the known support only for the independent, untimed reference."""
    repeats, n = 24, 1 << 17
    means = []
    layers = case.net.arrays()
    for child in seed.spawn(repeats):
        rng = np.random.default_rng(child)
        total = 0.0
        for _ in range(n // BATCH):
            total += evaluate(case.support_points(rng, BATCH), layers).sum()
        means.append(total / n * case.volume)
    return np.mean(means), np.std(means, ddof=1) / sqrt(repeats), repeats * n


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=("structured", "bumps"))
    parser.add_argument("--output", type=Path)
    parser.add_argument("--seed", type=int, default=20261120)
    parser.add_argument("--mc-repeats", type=int, default=11)
    parser.add_argument("--mc-powers", type=int, nargs="+",
                        help="draw 2**p independent uniform samples for each listed p")
    parser.add_argument("--sat-repeats", type=int, default=3)
    args = parser.parse_args()
    if (args.seed < 0 or args.mc_repeats < 1 or args.sat_repeats < 0
            or (args.mc_powers and min(args.mc_powers) < 0)):
        parser.error("invalid seed, repeat count or MC sample power")
    if args.suite == "structured":
        cases = [Case("Oblique hinge", 2, Network([[[0.5, 0.5]], [[1]]], [[-0.25], [0]]),
                      (8, 10, 12, 14, 16, 18)),
                 Case("Maximum", 2, Network([[[1, -1], [0, 1]], [[1, 1]]], [[0, 0], [0]]),
                      (4, 5, 6, 7, 8, 10))]
        powers = (16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28)
    else:
        cases = [bump(8, False, (3, 4, 6, 8)), bump(12, False, (2, 3, 4, 5)),
                 bump(8, True, (2, 3, 4, 5))]
        powers = (12, 14, 16, 18, 20, 22, 24, 25, 26, 27)

    fields = ["network", "dimension", "depth", "widths", "support_volume", "seed",
              "method", "k", "m", "samples", "repeat", "hits", "estimate", "seconds",
              "absolute_error", "relative_error", "reference", "reference_se", "reference_samples",
              "bound"]
    output = args.output or Path(args.suite + "_timings.csv")
    if args.sat_repeats:
        approximate([[[1]]], [[0]], 2)
    with output.open("w", newline="") as f:
        writer = csv.DictWriter(f, fields)
        writer.writeheader()
        for i, case in enumerate(cases):
            entropy = [args.seed, 3 if case.radius else 4, i]
            seed = np.random.SeedSequence([*entropy, 0])
            if case.radius:
                ref, se, ref_n = bump_reference(case, seed)
            else:
                ref, se, ref_n = reference(case.net, case.d, 22, 16, seed)
            base = dict(network=case.name, dimension=case.d, depth=len(case.net.weights) - 1,
                        widths="x".join(str(len(w)) for w in case.net.weights[:-1]),
                        support_volume=case.volume if case.radius else "", seed=args.seed,
                        reference=ref, reference_se=se, reference_samples=ref_n)
            # Independent repetitions for each timed budget. The two SAT modes
            # are separate CNF builds and solves.
            settings = [("SAT", case.bits, args.sat_repeats),
                        ("MC", args.mc_powers or powers, args.mc_repeats)]
            if case.radius:
                settings.append(("Nearest SAT", case.bits, args.sat_repeats))
            jobs = [(method, size, r) for method, sizes, repeats in settings
                    for size in sizes for r in range(1, repeats + 1)]
            np.random.default_rng([*entropy, 2]).shuffle(jobs)
            timed_mc(case, BATCH, 0)
            for method, size, repeat in jobs:
                if method in ("SAT", "Nearest SAT"):
                    result = approximate(case.net.weights, case.net.biases, size,
                                         rounding="midpoint" if method == "SAT" else "nearest")
                    value, elapsed = float(result.estimate), result.total_seconds
                    details = dict(k=result.k, m=result.m, bound=float(result.error_bound))
                else:
                    n = 1 << size
                    value, elapsed, hits = timed_mc(case, n, [*entropy, 1, 0, size, repeat])
                    details = dict(samples=n, hits=hits if case.radius else "")
                error = abs(value - ref)
                writer.writerow(dict(**base, **details, method=method, repeat=repeat,
                                     estimate=value, seconds=elapsed, absolute_error=error,
                                     relative_error=error / abs(ref)))
                f.flush()
            print(f"{case.name}: reference {ref:.9g} (SE {se:.2g})", flush=True)


if __name__ == "__main__":
    main()
