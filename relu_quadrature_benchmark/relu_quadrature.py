"""Integrate scalar rational ReLU networks using one unweighted model count.

The network must map [0,1)^d into [0,1). Each hidden affine map is followed
by ReLU; the final affine map is the output. Module API: approximate(weights,
biases, k, counter=...). A counter is a callable taking a CNF and returning an
integer. Use command_counter(...) to adapt a DIMACS command-line program.
"""
from __future__ import annotations

import argparse
import json
import math
import operator
import re
import shlex
import subprocess
import tempfile
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
from time import perf_counter


class CNF:
    """DIMACS literals. Variable 1 is forced true, so literal -1 is false."""

    def __init__(self):
        self.nvars = 1
        self.clauses = [(1,)]
        self.input_variables = []  # Independent support: gates are uniquely determined.
        self._gates = {}

    def new_var(self):
        self.nvars += 1
        return self.nvars

    def gate(self, kind, a, b):
        """AND or XOR with constant folding and reuse of equal gates."""
        if kind == "and":
            if -1 in (a, b) or a == -b:
                return -1
            if a == 1 or a == b:
                return b
            if b == 1:
                return a
        elif kind == "xor":
            if a == b:
                return -1
            if a == -b:
                return 1
            if abs(a) == 1:
                return -b if a == 1 else b
            if abs(b) == 1:
                return -a if b == 1 else a
        else:
            raise ValueError("unknown gate")
        key = (kind, min(a, b), max(a, b))
        if key in self._gates:
            return self._gates[key]
        z = self.new_var()
        if kind == "and":
            self.clauses.extend([(-z, a), (-z, b), (z, -a, -b)])
        else:
            self.clauses.extend([(-a, -b, -z), (a, b, -z),
                                 (a, -b, z), (-a, b, z)])
        self._gates[key] = z
        return z

    def input_word(self, n):
        bits = [self.new_var() for _ in range(n)]
        self.input_variables.extend(bits)
        # Some solvers infer the variable set from occurrences.
        self.clauses.extend((v, -v) for v in bits)
        return Word(bits + [-1], (1 << n) - 1)

    def write_dimacs(self, path):
        with Path(path).open("w", encoding="ascii") as out:
            out.write(f"p cnf {self.nvars} {len(self.clauses)}\n")
            for clause in self.clauses:
                out.write(" ".join(map(str, clause)) + " 0\n")


@dataclass
class Word:
    bits: list[int]  # Little-endian two's-complement literals; sign is last.
    bound: int       # Certified upper bound on the absolute integer value.


def add(cnf, left, right):
    carry = -1
    out = []
    for i, (a, b) in enumerate(zip(left, right, strict=True)):
        ab = cnf.gate("xor", a, b)
        out.append(cnf.gate("xor", ab, carry))
        if i + 1 < len(left):
            both = cnf.gate("and", a, b)
            propagated = cnf.gate("and", ab, carry)
            carry = -cnf.gate("and", -both, -propagated)
    return out


def affine(cnf, inputs, coefficients, bias):
    """Compute a signed integer affine form exactly at its final bit width."""
    bound = abs(bias) + sum(abs(a) * x.bound for a, x in zip(coefficients, inputs))
    width = bound.bit_length() + 1
    terms = []
    for a, x in zip(coefficients, inputs, strict=True):
        if not a:
            continue
        bits = (x.bits + [x.bits[-1]] * max(0, width - len(x.bits)))[:width]
        if a < 0:
            # -x = (~x) + 1 modulo 2**width.
            a = -a
            bits = [-v for v in bits]
            bias += a
        while a:
            shift = (a & -a).bit_length() - 1
            if shift < width:
                terms.append([-1] * shift + bits[:width - shift])
            a &= a - 1
    total = [1 if (bias >> i) & 1 else -1 for i in range(width)]
    for term in terms:
        total = add(cnf, total, term)
    return Word(total, bound)


def as_fraction(x):
    if isinstance(x, bool):
        raise ValueError("a coefficient must be a finite rational number")
    # In Python, 0.1 denotes its displayed decimal. Fraction.from_float(x)
    # can be passed explicitly when the exact binary float is intended.
    return x if isinstance(x, Fraction) else Fraction(str(x))


def normalize(weights, biases):
    if len(weights) == 0 or len(weights) != len(biases):
        raise ValueError("provide one weight matrix and bias vector per layer")
    layers = []
    n_in = None
    for n, (matrix, vector) in enumerate(zip(weights, biases), 1):
        if not len(matrix) or len(matrix) != len(vector):
            raise ValueError(f"layer {n}: incompatible number of rows and biases")
        rows = [tuple(as_fraction(v) for v in row) for row in matrix]
        if n_in is None:
            n_in = len(rows[0])
            if n_in == 0:
                raise ValueError("the input dimension must be positive")
        if any(len(row) != n_in for row in rows):
            raise ValueError(f"layer {n}: each weight row must have {n_in} entries")
        layers.append((rows, tuple(as_fraction(v) for v in vector)))
        n_in = len(rows)
    if n_in != 1:
        raise ValueError("the output layer must have exactly one neuron")
    return layers


@dataclass
class Problem:
    cnf: CNF
    input_bits: int
    output_bits: int
    error_bound: Fraction
    dimension: int = 1


def build_problem(weights, biases, k, input_bits=None, *, rounding="floor"):
    """Compile the threshold on a tensor grid with m bits per input coordinate."""
    k = operator.index(k)
    if k < 1:
        raise ValueError("k must be positive")
    if rounding not in ("floor", "nearest"):
        raise ValueError("rounding must be 'floor' or 'nearest'")
    layers = normalize(weights, biases)
    dimension = len(layers[0][0][0])
    lipschitz = Fraction(1)
    pieces = 1
    for i, (rows, _) in enumerate(layers):
        lipschitz *= max(sum(map(abs, row)) for row in rows)
        if i + 1 < len(layers):
            pieces *= len(rows) + 1
    # The mean max-norm distance from a cell's lower corner is h*d/(d+1).
    # Each coordinate slice also has variation <= pieces. Telescoping the
    # d one-dimensional quadrature errors gives the second bound.
    grid_constant = min(lipschitz * dimension / (dimension + 1), dimension * pieces)
    # Choose the smallest m >= k with grid error at most half an output step.
    extra = (max(1, math.ceil(2 * grid_constant)) - 1).bit_length()
    m = k + extra if input_bits is None else operator.index(input_bits)
    if m < k:
        raise ValueError("input_bits must be at least k")
    cnf = CNF()
    previous = [cnf.input_word(m) for _ in range(dimension)]
    threshold = cnf.input_word(k)
    denominator = 1 << m
    for i, (rows, offsets) in enumerate(layers):
        scale = math.lcm(*(a.denominator for row in rows for a in row),
                         *(b.denominator for b in offsets))
        current = []
        for row, b in zip(rows, offsets):
            coefficients = [int(a * scale) for a in row]
            value = affine(cnf, previous, coefficients, int(b * scale) * denominator)
            if i + 1 < len(layers):
                nonnegative = -value.bits[-1]
                value.bits = [cnf.gate("and", v, nonnegative)
                              for v in value.bits[:-1]] + [-1]
            current.append(value)
        previous = current
        denominator *= scale
    # t < floor(2**k * U/D) iff U - (D/2**k)*(t+1) >= 0.
    step = denominator >> k
    if rounding == "floor":
        difference = affine(cnf, [previous[0], threshold], [1, -step], -step)
    else:
        # t < floor(2**k * U/D + 1/2) iff 2*U >= step*(2*t+1).
        difference = affine(cnf, [previous[0], threshold], [2, -2 * step], -step)
    cnf.clauses.append((-difference.bits[-1],))
    bound = Fraction(grid_constant, 1 << m) + Fraction(1, 1 << (k + (rounding == "nearest")))
    return Problem(cnf, m, k, bound, dimension)


def ganak_counter(cnf):
    """Count with the unweighted integer Python binding. Install pyganak."""
    from pyganak import Counter
    solver = Counter(seed=0)
    solver.new_vars(cnf.nvars)
    solver.add_clauses([list(clause) for clause in cnf.clauses])
    return solver.count()


COUNT_LINE = r"^\s*(?:s\s+mc\s+|c\s+s\s+exact\s+(?:arb\s+)?int\s+|s\s+)?([0-9]+)\s*$"


def command_counter(command, count_pattern=COUNT_LINE, timeout=None, success_codes=(0,)):
    """Adapt a CLI exact counter. {cnf} is the input, {out} an optional result file.

    A custom regex must capture the decimal integer count in its first group.
    stdout is parsed unless {out} is present. Arguments are passed without a shell.
    """
    args = shlex.split(command) if isinstance(command, str) else list(command)
    if not args or not any("{cnf}" in arg for arg in args):
        raise ValueError("the counter command must include {cnf}")
    pattern = re.compile(count_pattern, re.MULTILINE)
    if pattern.groups != 1:
        raise ValueError("the count regex must have one capture group")
    uses_file = any("{out}" in arg for arg in args)

    def count(cnf):
        with tempfile.TemporaryDirectory() as tmp:
            query, output = Path(tmp) / "query.cnf", Path(tmp) / "result.txt"
            cnf.write_dimacs(query)
            argv = [arg.replace("{cnf}", str(query)).replace("{out}", str(output))
                    for arg in args]
            proc = subprocess.run(argv, capture_output=True, text=True, timeout=timeout)
            if proc.returncode not in success_codes:
                raise RuntimeError(f"counter exit {proc.returncode}: "
                                   f"{(proc.stderr or proc.stdout)[-1000:]}")
            result = output.read_text() if uses_file else proc.stdout
            counts = {int(match.group(1)) for match in pattern.finditer(result)}
            if len(counts) != 1:
                raise ValueError("expected one unambiguous integer count; set --count-regex")
            return counts.pop()
    return count


@dataclass
class Result:
    estimate: Fraction
    error_bound: Fraction
    count: int
    m: int
    k: int
    variables: int
    clauses: int
    build_seconds: float
    count_seconds: float
    total_seconds: float
    dimension: int = 1


def approximate(weights, biases, k, counter=ganak_counter, input_bits=None, *, rounding="floor"):
    """Integrate with uncorrected floors (default) or nearest rounding.

    The default grid gives absolute error <= (3/2)*2**(-k). To certify
    tolerance epsilon, use k >= ceil(log2(3/(2*epsilon))).
    """
    start = perf_counter()
    problem = build_problem(weights, biases, k, input_bits, rounding=rounding)
    built = perf_counter()
    count = operator.index(counter(problem.cnf))
    counted = perf_counter()
    m, k = problem.input_bits, problem.output_bits
    grid_size = 1 << (m * problem.dimension)
    if not 0 <= count <= grid_size * ((1 << k) - (rounding == "floor")):
        raise ValueError("invalid model count for this query")
    estimate = Fraction(count, grid_size << k)
    return Result(estimate, problem.error_bound, count, m, k,
                  problem.cnf.nvars, len(problem.cnf.clauses),
                  built - start, counted - built, perf_counter() - start, problem.dimension)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("network", type=Path, help="JSON with weights and biases arrays")
    parser.add_argument("-k", type=int, required=True, help="requested output bits")
    parser.add_argument("--input-bits", type=int, help="grid bits per coordinate (at least k)")
    parser.add_argument("--rounding", choices=("floor", "nearest"), default="floor")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--counter", help="external counter command containing {cnf}")
    group.add_argument("--emit-cnf", type=Path, help="write DIMACS and exit without counting")
    parser.add_argument("--count-regex", default=COUNT_LINE)
    parser.add_argument("--timeout", type=float, help="external counter timeout in seconds")
    parser.add_argument("--success-codes", type=int, nargs="+", default=[0])
    args = parser.parse_args()
    try:
        data = json.loads(args.network.read_text(), parse_float=Decimal)
        weights, biases = data["weights"], data["biases"]
        if args.emit_cnf:
            problem = build_problem(weights, biases, args.k, args.input_bits, rounding=args.rounding)
            problem.cnf.write_dimacs(args.emit_cnf)
            print(json.dumps({"dimension": problem.dimension,
                              "m": problem.input_bits, "k": problem.output_bits,
                              "error_bound": str(problem.error_bound)}))
            return
        counter = command_counter(args.counter, args.count_regex, args.timeout,
                                  args.success_codes) if args.counter else ganak_counter
        answer = approximate(weights, biases, args.k, counter, args.input_bits, rounding=args.rounding)
        print(json.dumps(vars(answer), default=str, indent=2))
    except (OSError, ValueError, TypeError, KeyError, ZeroDivisionError,
            ImportError, RuntimeError, subprocess.TimeoutExpired) as exc:
        parser.exit(2, f"error: {exc}\n")


if __name__ == "__main__":
    main()
