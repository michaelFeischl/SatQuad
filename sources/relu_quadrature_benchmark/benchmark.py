"""Run the numerical experiments and verify each result using integer arithmetic."""
import argparse
import csv
import json
import platform
import random
import sys
from fractions import Fraction
from importlib.metadata import version
from pathlib import Path

from relu_quadrature import approximate

HERE = Path(__file__).resolve().parent
INTEGRALS = {"ramp": Fraction(3, 10), "hinge": Fraction(17, 72),
             "tent": Fraction(13, 72)}


def grid_sum(name, m, k):
    """Independent exact floor-sum oracle for the three closed-form functions."""
    n, q = 1 << m, 1 << k
    if name == "ramp":
        return sum(((n + j) * q) // (5 * n) for j in range(n))
    if name == "hinge":
        # F(j/n) = 1/8 + max(3*j-n, 0)/(6*n).
        return sum(((3*n + 4*max(3*j-n, 0)) * q) // (24*n) for j in range(n))
    if name == "tent":
        # F(j/n) = 1/8 + max(2*n-3*abs(2*j-n), 0)/(12*n).
        return sum(((3*n + 2*max(2*n-3*abs(2*j-n), 0)) * q) // (24*n)
                   for j in range(n))
    raise ValueError(name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, nargs="+", default=list(range(4, 17, 2)))
    parser.add_argument("--repeats", type=int, default=5)
    parser.add_argument("--output", type=Path, default=HERE / "timings.csv")
    args = parser.parse_args()
    if args.repeats < 1 or min(args.bits) < 1:
        parser.error("bits and repeats must be positive")
    networks = {name: json.loads((HERE / "examples" / f"{name}.json").read_text())
                for name in INTEGRALS}
    jobs = [(name, k, repeat) for repeat in range(1, args.repeats+1)
            for k in args.bits for name in INTEGRALS]
    random.Random(20261119).shuffle(jobs)
    # A single untimed warm-up imports the native binding; all timed solves are fresh.
    approximate(**networks["ramp"], k=2)
    refs = {}
    fields = ["network", "k", "m", "repeat", "variables", "clauses", "count",
              "reference_count", "estimate", "integral", "absolute_error", "bound",
              "build_seconds", "count_seconds", "total_seconds"]
    print(f"Python {platform.python_version()}, pyganak {version('pyganak')}, "
          f"{len(jobs)} sequential solves", flush=True)
    with args.output.open("w", newline="") as f:
        out = csv.DictWriter(f, fields)
        out.writeheader()
        for i, (name, k, repeat) in enumerate(jobs, 1):
            r = approximate(**networks[name], k=k)
            key = name, r.m, k
            if key not in refs:
                refs[key] = grid_sum(*key)
            error = abs(r.estimate - INTEGRALS[name])
            if r.count != refs[key] or error > r.error_bound or r.error_bound > Fraction(1, 1 << k):
                raise ArithmeticError(f"failed numerical check for {key}, count={r.count}")
            out.writerow(dict(network=name, k=k, m=r.m, repeat=repeat, variables=r.variables,
                              clauses=r.clauses, count=r.count, reference_count=refs[key],
                              estimate=r.estimate, integral=INTEGRALS[name], absolute_error=error,
                              bound=r.error_bound, build_seconds=r.build_seconds,
                              count_seconds=r.count_seconds, total_seconds=r.total_seconds))
            f.flush()
            if i % 10 == 0 or i == len(jobs):
                print(f"{i}/{len(jobs)} verified", file=sys.stderr, flush=True)


if __name__ == "__main__":
    main()
