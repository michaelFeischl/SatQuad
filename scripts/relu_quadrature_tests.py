#!/usr/bin/env python3
"""Independent bounded checks of the supplied ReLU quadrature implementation.

Uses only Python's standard library. This is executable test evidence, not a
formal proof or a replacement for the exact-counter and output-range premises.
"""
from __future__ import annotations

import csv
import importlib.util
import itertools
import json
import random
import sys
import tempfile
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "relu_quadrature_benchmark"
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("relu_quadrature_under_test", SOURCE / "relu_quadrature.py")
rq = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = rq
spec.loader.exec_module(rq)
STATS = Counter()


def value(lit, assignment):
    result = assignment.get(abs(lit))
    return None if result is None else result == (lit > 0)


def propagate(clauses, initial):
    """Clause-only unit propagation; no gate metadata or encoder evaluator."""
    assignment = dict(initial)
    while True:
        changed = False
        for clause in clauses:
            if any(value(lit, assignment) is True for lit in clause):
                continue
            pending = {lit for lit in clause if value(lit, assignment) is None}
            if any(-lit in pending for lit in pending):
                continue
            if not pending:
                return None
            if len(pending) == 1:
                lit = pending.pop()
                assignment[abs(lit)] = lit > 0
                changed = True
        if not changed:
            return assignment


def brute_count(cnf, initial=None):
    initial = initial or {}
    remaining = [v for v in range(1, cnf.nvars + 1) if v not in initial]
    assert len(remaining) <= 12
    count = 0
    for bits in itertools.product([False, True], repeat=len(remaining)):
        assignment = initial | dict(zip(remaining, bits))
        count += all(any(value(v, assignment) for v in c) for c in cnf.clauses)
    return count


def bits_assignment(bits, number):
    return {var: bool((number >> i) & 1) for i, var in enumerate(bits)}


def signed(bits, assignment):
    unsigned = sum(1 << i for i, lit in enumerate(bits) if value(lit, assignment))
    return unsigned - ((1 << len(bits)) if value(bits[-1], assignment) else 0)


def gate_checks():
    for kind in ("and", "xor"):
        for a, b in itertools.product((1, -1, 2, -2, 3, -3), repeat=2):
            cnf = rq.CNF()
            assert [cnf.new_var(), cnf.new_var()] == [2, 3]
            output = cnf.gate(kind, a, b)
            assert output == cnf.gate(kind, b, a)
            for x, y in itertools.product((False, True), repeat=2):
                initial = {1: True, 2: x, 3: y}
                expected = (value(a, initial) and value(b, initial)) if kind == "and" else value(a, initial) != value(b, initial)
                assignment = propagate(cnf.clauses, initial)
                assert assignment is not None and len(assignment) == cnf.nvars
                assert value(output, assignment) == expected
                assert brute_count(cnf, initial) == 1
                STATS["gate_truth_cases"] += 1


def arithmetic_checks():
    for width in range(1, 5):
        cnf = rq.CNF()
        left = [cnf.new_var() for _ in range(width)]
        right = [cnf.new_var() for _ in range(width)]
        output = rq.add(cnf, left, right)
        for a, b in itertools.product(range(1 << width), repeat=2):
            assignment = propagate(cnf.clauses, {1: True} | bits_assignment(left, a) | bits_assignment(right, b))
            assert assignment is not None and len(assignment) == cnf.nvars
            actual = sum(1 << i for i, lit in enumerate(output) if value(lit, assignment))
            assert actual == (a + b) % (1 << width)
            STATS["adder_cases"] += 1
    for width in range(1, 4):
        for a, b, bias in itertools.product(range(-3, 4), range(-3, 4), range(-2, 3)):
            cnf = rq.CNF()
            left = [cnf.new_var() for _ in range(width)]
            right = [cnf.new_var() for _ in range(width)]
            output = rq.affine(cnf, [rq.Word(left, 1 << (width - 1)), rq.Word(right, 1 << (width - 1))], [a, b], bias)
            for x, y in itertools.product(range(-(1 << (width - 1)), 1 << (width - 1)), repeat=2):
                assignment = propagate(cnf.clauses, {1: True} | bits_assignment(left, x) | bits_assignment(right, y))
                assert assignment is not None and len(assignment) == cnf.nvars
                actual = signed(output.bits, assignment)
                assert actual == a * x + b * y + bias
                assert abs(actual) <= output.bound
                STATS["signed_affine_cases"] += 1


def evaluate(network, x):
    values = [x]
    for i, (matrix, biases) in enumerate(zip(network["weights"], network["biases"], strict=True)):
        values = [sum(Q(a) * y for a, y in zip(row, values, strict=True)) + Q(b) for row, b in zip(matrix, biases, strict=True)]
        if i + 1 < len(network["weights"]):
            values = [max(Q(0), y) for y in values]
    assert len(values) == 1
    return values[0]


def affine_pieces(network):
    """Independent symbolic piecewise-affine realization on the closed interval."""
    pieces = [(Q(0), Q(1), [(Q(1), Q(0))])]
    for layer, (matrix, biases) in enumerate(zip(network["weights"], network["biases"], strict=True)):
        next_pieces = []
        hidden = layer + 1 < len(network["weights"])
        for lo, hi, inputs in pieces:
            forms = [(sum(Q(w) * a for w, (a, _) in zip(row, inputs, strict=True)), Q(bias) + sum(Q(w) * b for w, (_, b) in zip(row, inputs, strict=True))) for row, bias in zip(matrix, biases, strict=True)]
            cuts = {lo, hi}
            if hidden:
                cuts.update(-b / a for a, b in forms if a and lo < -b / a < hi)
            cuts = sorted(cuts)
            for left, right in zip(cuts, cuts[1:]):
                middle = (left + right) / 2
                outputs = [(a, b) if not hidden or a * middle + b > 0 else (Q(0), Q(0)) for a, b in forms]
                next_pieces.append((left, right, outputs))
        pieces = next_pieces
    return [(lo, hi, forms[0][0], forms[0][1]) for lo, hi, forms in pieces]


def integral(pieces):
    return sum((hi - lo) * (a * (hi + lo) / 2 + b) for lo, hi, a, b in pieces)


def range_check(pieces):
    for lo, hi, a, b in pieces:
        assert 0 <= a * lo + b < 1
        assert 0 <= a * hi + b <= 1
        assert hi == 1 or a * hi + b < 1


def constants(network):
    k, r = Q(1), 1
    for i, matrix in enumerate(network["weights"]):
        k *= max(sum(abs(Q(v)) for v in row) for row in matrix)
        if i + 1 < len(network["weights"]):
            r *= len(matrix) + 1
    return min(k / 2, r)


def exact_grid_sum(pieces, m, k):
    """Floor sum by exact affine integer formulas, independent of the network encoder."""
    count = 0
    n, q = 1 << m, 1 << k
    for lo, hi, a, b in pieces:
        start = -(-(lo * n).numerator // (lo * n).denominator)
        stop = -(-(hi * n).numerator // (hi * n).denominator)
        slope, offset = a * q / n, b * q
        den = slope.denominator * offset.denominator
        ai, bi = int(slope * den), int(offset * den)
        count += sum((ai * j + bi) // den for j in range(start, stop))
    return count


def network_check(network, k, m=None):
    pieces = affine_pieces(network)
    range_check(pieces)
    automatic_precision = m is None
    problem = rq.build_problem(**network, k=k, input_bits=m)
    m = problem.input_bits
    assert problem.output_bits == k and m >= k
    assert all(1 <= len(c) <= 3 and all(1 <= abs(v) <= problem.cnf.nvars for v in c) for c in problem.cnf.clauses)
    declared = {abs(v) for c in problem.cnf.clauses for v in c}
    assert declared == set(range(1, problem.cnf.nvars + 1))
    d = constants(network)
    assert problem.error_bound == d / (1 << m) + Q(1, 1 << k)
    if automatic_precision:
        assert d / (1 << m) <= Q(1, 1 << (k + 1))
        assert m == k or d / (1 << (m - 1)) > Q(1, 1 << (k + 1))
    count = 0
    for j in range(1 << m):
        y = evaluate(network, Q(j, 1 << m)) * (1 << k)
        floor = y.numerator // y.denominator
        for t in range(1 << k):
            initial = {1: True} | bits_assignment(range(2, m + 2), j) | bits_assignment(range(m + 2, m + k + 2), t)
            assignment = propagate(problem.cnf.clauses, initial)
            assert (assignment is not None) == (t < floor)
            if assignment is not None:
                assert len(assignment) == problem.cnf.nvars, "unconstrained auxiliary variable"
                assert all(any(value(v, assignment) for v in c) for c in problem.cnf.clauses)
                count += 1
            STATS["network_input_threshold_cases"] += 1
    assert count == exact_grid_sum(pieces, m, k)
    if problem.cnf.nvars <= 12:
        assert brute_count(problem.cnf) == count
        STATS["whole_cnf_bruteforce_cases"] += 1
    result = rq.approximate(**network, k=k, input_bits=m, counter=lambda cnf: count)
    assert result.estimate == Q(count, 1 << (m + k))
    assert abs(result.estimate - integral(pieces)) <= result.error_bound
    STATS["network_cases"] += 1


def example_and_random_checks():
    for name, target in [("ramp", Q(3, 10)), ("hinge", Q(17, 72)), ("tent", Q(13, 72))]:
        network = json.loads((SOURCE / "tests" / "fixtures" / f"{name}.json").read_text())
        pieces = affine_pieces(network)
        range_check(pieces)
        assert integral(pieces) == target
        for k in range(1, 4):
            network_check(network, k)
        STATS["example_integrals"] += 1
    for b in ["0", "1/8", "1/2", "7/8"]:
        network_check({"weights": [[[0]]], "biases": [[b]]}, 3)
    network_check({"weights": [[[1]]], "biases": [[0]]}, 2, 3)
    rng = random.Random(20261119)
    for case in range(28):
        widths = [1] + [rng.randint(1, 3) for _ in range(case % 3)] + [1]
        weights, biases = [], []
        for n, p in zip(widths[1:], widths):
            weights.append([[Q(rng.randint(-4, 4), rng.randint(1, 4)) for _ in range(p)] for _ in range(n)])
            biases.append([Q(rng.randint(-4, 4), rng.randint(1, 4)) for _ in range(n)])
        network = {"weights": weights, "biases": biases}
        endpoints = [a * x + b for lo, hi, a, b in affine_pieces(network) for x in (lo, hi)]
        low, high = min(endpoints), max(endpoints)
        factor = 2 * (high - low + 1)
        weights[-1][0] = [a / factor for a in weights[-1][0]]
        biases[-1][0] = (biases[-1][0] - low) / factor + Q(1, 4)
        network_check(network, 1 + case % 2, 2 + case % 2)


def csv_checks():
    rows = list(csv.DictReader((SOURCE / "tests" / "fixtures" / "timings.csv").open()))
    assert Counter(row["method"] for row in rows) == {"SAT": 105, "MC": 264}
    mc_records = Counter()
    for row in rows:
        if row["method"] != "MC":
            continue
        name = row["network"]
        area = {"ramp": Q(3, 10), "hinge": Q(17, 72), "tent": Q(13, 72)}[name]
        error = abs(float(row["estimate"]) - float(area))
        assert float(row["reference"]) == float(area)
        assert float(row["absolute_error"]) == error
        assert float(row["relative_error"]) == error / area
        assert float(row["seconds"]) > 0
        mc_records[(name, int(row["samples"]), int(row["repeat"]))] += 1
        STATS["mc_csv_rows"] += 1
    assert mc_records == Counter({(name, 1 << p, repeat): 1
        for name in ("ramp", "hinge", "tent") for p in range(10, 25, 2) for repeat in range(1, 12)})
    rows = [row for row in rows if row["method"] == "SAT"]
    cache, records = {}, Counter()
    for row in rows:
        name, k, m = row["network"], int(row["k"]), int(row["m"])
        key = name, k, m
        records[(name, k, int(row["repeat"]))] += 1
        if key not in cache:
            network = json.loads((SOURCE / "tests" / "fixtures" / f"{name}.json").read_text())
            pieces = affine_pieces(network)
            range_check(pieces)
            problem = rq.build_problem(**network, k=k)
            cache[key] = (exact_grid_sum(pieces, m, k), integral(pieces), problem)
        count, area, problem = cache[key]
        estimate = Q(count, 1 << (m + k))
        assert int(row["count"]) == int(row["reference_count"]) == count
        assert float(row["reference"]) == float(area)
        assert float(row["estimate"]) == float(estimate)
        assert float(row["absolute_error"]) == float(abs(estimate - area))
        assert float(row["bound"]) == float(problem.error_bound)
        assert abs(estimate - area) <= problem.error_bound <= Q(3, 1 << (k + 1))
        assert int(row["variables"]) == problem.cnf.nvars
        assert int(row["clauses"]) == len(problem.cnf.clauses)
        assert m == problem.input_bits
        build, count_time, total = map(float, (row["build_seconds"], row["count_seconds"], row["seconds"]))
        assert build >= 0 and count_time >= 0 and total >= build + count_time
        STATS["csv_rows"] += 1
    assert records == Counter({(name, k, repeat): 1 for name in ("ramp", "hinge", "tent") for k in range(4, 17, 2) for repeat in range(1, 6)})
    STATS["csv_unique_counts"] = len(cache)


def boundary_checks():
    for d in [Q(n, den) for n in range(65) for den in range(1, 13)]:
        # Check the integer bit-length expression against its exact minimum
        # characterization, including values on both sides of powers of two.
        extra = (max(1, -(-(2 * d).numerator // (2 * d).denominator)) - 1).bit_length()
        assert d / (1 << extra) <= Q(1, 2)
        assert not extra or d / (1 << (extra - 1)) > Q(1, 2)
        STATS["precision_policy_cases"] += 1
    for k, m in [(0, None), (-1, None), (2, 1)]:
        try:
            rq.build_problem([[[0]]], [[0]], k, m)
        except ValueError:
            STATS["rejected_precision_cases"] += 1
        else:
            raise AssertionError("invalid precision accepted")
    # Explicitly demonstrate the documented promise boundary. This is not a
    # bug: the API assumes range membership and is not a range verifier.
    result = rq.approximate([[[0]]], [[-1]], 1, counter=lambda cnf: brute_count(cnf))
    assert abs(result.estimate - Q(-1)) > result.error_bound
    STATS["range_promise_boundary_demonstrations"] += 1
    cnf = rq.CNF()
    cnf.input_word(2)
    assert brute_count(cnf) == 4
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "test.cnf"
        cnf.write_dimacs(path)
        lines = path.read_text().splitlines()
        assert lines[0] == f"p cnf {cnf.nvars} {len(cnf.clauses)}"
        assert [tuple(map(int, line.split()[:-1])) for line in lines[1:]] == cnf.clauses
    STATS["dimacs_roundtrip"] += 1


def command_adapter_checks():
    cnf = rq.CNF()
    cnf.input_word(2)
    for line in ["4", "s mc 4", "c s exact arb int 4", "s 4"]:
        counter = rq.command_counter([sys.executable, "-c", "import sys; print(sys.argv[1])", line, "{cnf}"])
        assert counter(cnf) == 4
        STATS["command_adapter_cases"] += 1
    counter = rq.command_counter([sys.executable, "-c", "import pathlib,sys; pathlib.Path(sys.argv[1]).write_text('models = 4')", "{out}", "{cnf}"], count_pattern=r"^models = ([0-9]+)$")
    assert counter(cnf) == 4
    STATS["command_adapter_cases"] += 1
    for program, exception in [("print('s mc 4\\ns mc 5')", ValueError), ("print('SATISFIABLE')", ValueError), ("raise SystemExit(7)", RuntimeError)]:
        counter = rq.command_counter([sys.executable, "-c", program, "{cnf}"])
        try:
            counter(cnf)
        except exception:
            STATS["command_adapter_rejections"] += 1
        else:
            raise AssertionError("counter response should have been rejected")


def main():
    for check in [gate_checks, arithmetic_checks, example_and_random_checks, csv_checks, boundary_checks, command_adapter_checks]:
        check()
        print(f"PASS {check.__name__}", flush=True)
    print(json.dumps(dict(sorted(STATS.items())), indent=2))


if __name__ == "__main__":
    main()
