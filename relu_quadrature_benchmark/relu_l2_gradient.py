"""Model-counting quadrature for ||F||_L2^2 and its parameter gradient.

Domain: [0,1)^d. Scalar rational ReLU network; output may have either sign
and need not lie in [0,1). The circuit differentiates before quantization.
ReLU'(0)=0. At degenerate parameters the returned integrated backpropagation
field need not be a classical gradient. Nonzero hidden preactivations almost
everywhere are a sufficient differentiability condition.
"""
from __future__ import annotations

import argparse
import copy
import json
import math
import operator
import os
import subprocess
import sys
from dataclasses import asdict, dataclass
from decimal import Decimal
from fractions import Fraction as F
from pathlib import Path
from time import perf_counter

from relu_quadrature import (CNF, COUNT_LINE, Word, add, affine, command_counter,
                             ganak_counter, normalize)


@dataclass(frozen=True)
class Parameter:
    """Zero-based layer and neuron indices; column=None denotes a bias."""
    layer: int
    row: int
    column: int | None = None

    def __post_init__(self):
        for name in ('layer', 'row', 'column'):
            value = getattr(self, name)
            if name == 'column' and value is None:
                continue
            value = operator.index(value)
            if value < 0:
                raise ValueError('parameter indices must be nonnegative')
            object.__setattr__(self, name, value)

    @property
    def name(self):
        if self.column is None:
            return f'bias:{self.layer}:{self.row}'
        return f'weight:{self.layer}:{self.row}:{self.column}'


def parameters(layers):
    return tuple(p for l, (rows, biases) in enumerate(layers)
                 for p in ([Parameter(l, i, j) for i, row in enumerate(rows)
                            for j in range(len(row))]
                           + [Parameter(l, i) for i in range(len(biases))]))


def constant(value):
    width = abs(value).bit_length() + 1
    return Word([1 if (value >> i) & 1 else -1 for i in range(width)], abs(value))


def constant_value(word):
    if any(abs(bit) != 1 for bit in word.bits):
        return None
    value = sum((bit == 1) << i for i, bit in enumerate(word.bits))
    return value-(1 << len(word.bits)) if word.bits[-1] == 1 else value


def multiply(cnf, left, right):
    """Exact bounded signed multiplication, using two's-complement gates."""
    for a, b in ((left, right), (right, left)):
        value = constant_value(a)
        if value is not None:
            return affine(cnf, [b], [value], 0)
    bound = left.bound * right.bound
    if not bound:
        return constant(0)
    width = bound.bit_length() + 1
    a = (left.bits + [left.bits[-1]] * width)[:width]
    b = (right.bits + [right.bits[-1]] * width)[:width]
    result = [-1] * width
    # Unsigned multiplication of sign-extended representations modulo 2^w
    # equals signed multiplication; the bound proves the result cannot overflow.
    for shift, bit in enumerate(b):
        if bit == -1:
            continue
        term = [-1] * shift + [cnf.gate('and', bit, v) for v in a[:width-shift]]
        result = add(cnf, result, term)
    return Word(result, bound)


@dataclass
class RationalWord:
    numerator: Word
    denominator: int


def linear(cnf, values, coefficients, bias=F(0)):
    denominator = math.lcm(bias.denominator,
                           *(v.denominator * a.denominator
                             for v, a in zip(values, coefficients, strict=True) if a))
    numerator = affine(cnf, [v.numerator for v in values],
                       [int(a * denominator / v.denominator) for v, a in zip(values, coefficients)],
                       int(bias * denominator))
    return RationalWord(numerator, denominator)


def positive(cnf, word):
    nonzero = -1
    for bit in word.bits:
        nonzero = -cnf.gate('and', -nonzero, -bit)
    return cnf.gate('and', -word.bits[-1], nonzero)


def mask(cnf, value, condition):
    return RationalWord(Word([cnf.gate('and', bit, condition) for bit in value.numerator.bits],
                             value.numerator.bound if condition != -1 else 0), value.denominator)


def product(cnf, left, right):
    return RationalWord(multiply(cnf, left.numerator, right.numerator),
                        left.denominator * right.denominator)


@dataclass
class Bounds:
    activations: list
    preactivations: list
    norm: F
    gradient: dict[Parameter, F]
    regions: int


def magnitude(interval):
    return max(map(abs, interval))


def analyze(layers):
    """Rational interval bounds, independent of the chosen grid precision."""
    activations = [[(F(0), F(1)) for _ in layers[0][0][0]]]
    preactivations = []
    regions = 1
    for l, (rows, biases) in enumerate(layers):
        z = []
        for row, bias in zip(rows, biases):
            lo = hi = bias
            for a, (xlo, xhi) in zip(row, activations[-1]):
                lo += min(a*xlo, a*xhi)
                hi += max(a*xlo, a*xhi)
            z.append((lo, hi))
        preactivations.append(z)
        activations.append([(max(F(0), lo), max(F(0), hi)) for lo, hi in z]
                           if l + 1 < len(layers) else z)
        if l + 1 < len(layers):
            regions *= len(rows) + 1
    output = magnitude(activations[-1][0])
    adjoints = [2*output]  # Bounds on d(F^2)/dz in the output layer.
    gradient = {}
    for l in reversed(range(len(layers))):
        rows, _ = layers[l]
        for i, bound in enumerate(adjoints):
            gradient[Parameter(l, i)] = bound
            for j, activation in enumerate(activations[l]):
                gradient[Parameter(l, i, j)] = bound*magnitude(activation)
        if l:
            adjoints = [sum(abs(rows[i][j])*adjoints[i] for i in range(len(rows)))
                        if preactivations[l-1][j][1] > 0 else F(0)
                        for j in range(len(rows[0]))]
    return Bounds(activations, preactivations, output**2, gradient, regions)


def clone_cnf(cnf):
    result = copy.copy(cnf)
    result.clauses = cnf.clauses.copy()
    result.input_variables = cnf.input_variables.copy()
    result._gates = cnf._gates.copy()
    return result


@dataclass
class SignedProblem:
    cnf: CNF
    parameter: Parameter | None  # None denotes squared norm.
    input_bits: int
    output_bits: int
    dimension: int
    offset: int
    maximum: int
    threshold_bits: int
    value_bound: F
    grid_error_bound: F
    quantization_error_bound: F
    known_count: int | None

    @property
    def error_bound(self):
        return self.grid_error_bound + self.quantization_error_bound

    def decode(self, count):
        count = operator.index(count)
        points = 1 << (self.input_bits*self.dimension)
        if not 0 <= count <= points*self.maximum:
            raise ValueError('invalid model count for the signed quadrature query')
        return (F(count, points)-self.offset)/(1 << self.output_bits)


@dataclass
class L2Circuit:
    cnf: CNF
    layers: list
    activations: list
    adjoints: list
    bounds: Bounds
    selected: tuple[Parameter, ...]
    m: int
    k: int
    dimension: int

    def problem(self, parameter=None):
        """Build an independent CNF query; leave the shared circuit unchanged."""
        if parameter is not None and parameter not in self.selected:
            raise ValueError('parameter was not selected when compiling this circuit')
        cnf = clone_cnf(self.cnf)
        if parameter is None:
            value = product(cnf, self.activations[-1][0], self.activations[-1][0])
            bound = self.bounds.norm
            offset = 0
            grid_constant = 2*self.dimension*self.bounds.regions*bound
        else:
            value = self.adjoints[parameter.layer][parameter.row]
            if parameter.column is not None:
                value = product(cnf, value, self.activations[parameter.layer][parameter.column])
            bound = self.bounds.gradient[parameter]
            offset = math.ceil((1 << self.k)*bound)
            grid_constant = 8*self.dimension*self.bounds.regions*bound
        maximum = math.ceil((1 << self.k)*bound)+offset
        bits = max(1, maximum.bit_length())
        threshold = cnf.input_word(bits)
        # t < floor(2^k U/D)+offset iff
        # 2^k U - D*t + D*(offset-1) >= 0. This works for negative U too.
        difference = affine(cnf, [value.numerator, threshold],
                            [1 << self.k, -value.denominator],
                            value.denominator*(offset-1))
        cnf.clauses.append((-difference.bits[-1],))
        integer = constant_value(value.numerator)
        known_count = (math.floor(F((1 << self.k)*integer, value.denominator))+offset) \
                      * (1 << (self.m*self.dimension)) if integer is not None else None
        if not bound:
            known_count = 0
        return SignedProblem(cnf, parameter, self.m, self.k, self.dimension, offset,
                             maximum, bits, bound, grid_constant/(1 << self.m),
                             F(1, 1 << self.k) if bound else F(0), known_count)


def compile_l2_gradient(weights, biases, k, input_bits=None, *, selected=None):
    """Compile shared forward evaluation and reverse-mode loss adjoints.

    Defaults choose m so each requested quantity has grid error <= 2^(-k-1).
    This conservative bound can require many bits for deep/wide networks.
    An explicit positive input_bits independently controls grid resolution.
    """
    k = operator.index(k)
    if k < 1:
        raise ValueError('k must be positive')
    layers = normalize(weights, biases)
    all_parameters = parameters(layers)
    valid_parameters = set(all_parameters)
    selected = all_parameters if selected is None else tuple(selected)
    if any(not isinstance(p, Parameter) or p not in valid_parameters for p in selected):
        raise ValueError('selected must contain valid Parameter objects')
    if len(set(selected)) != len(selected):
        raise ValueError('selected parameters must be distinct')
    bounds = analyze(layers)
    dimension = len(layers[0][0][0])
    grid_constant = max([2*dimension*bounds.regions*bounds.norm]
                        + [8*dimension*bounds.regions*bounds.gradient[p] for p in selected])
    extra = (max(1, math.ceil(2*grid_constant))-1).bit_length()
    m = k+extra if input_bits is None else operator.index(input_bits)
    if m < 1:
        raise ValueError('input_bits must be positive')
    cnf = CNF()
    activations = [[RationalWord(cnf.input_word(m), 1 << m) for _ in range(dimension)]]
    masks = []
    for l, (rows, offsets) in enumerate(layers):
        current, conditions = [], []
        for i, (row, bias) in enumerate(zip(rows, offsets)):
            value = linear(cnf, activations[-1], row, bias)
            if l + 1 < len(layers):
                lo, hi = bounds.preactivations[l][i]
                condition = -1 if hi <= 0 else (1 if lo > 0 else positive(cnf, value.numerator))
                conditions.append(condition)
                value = mask(cnf, value, condition)
            current.append(value)
        activations.append(current)
        masks.append(conditions)
    adjoints = [None]*len(layers)
    adjoints[-1] = [linear(cnf, activations[-1], [F(2)])]
    for l in reversed(range(len(layers)-1)):
        next_rows, _ = layers[l+1]
        adjoints[l] = [mask(cnf, linear(cnf, adjoints[l+1],
                                      [row[j] for row in next_rows]), masks[l][j])
                       for j in range(len(layers[l][0]))]
    return L2Circuit(cnf, layers, activations, adjoints, bounds, selected, m, k, dimension)


@dataclass
class IntegralResult:
    estimate: F
    error_bound: F
    grid_error_bound: F
    quantization_error_bound: F
    count: int
    offset: int
    threshold_bits: int
    variables: int
    clauses: int
    build_seconds: float
    count_seconds: float


@dataclass
class GradientComponent:
    parameter: Parameter
    integral: IntegralResult


@dataclass
class L2GradientResult:
    squared_norm: IntegralResult
    weight_gradient: list
    bias_gradient: list
    components: list[GradientComponent]
    dimension: int
    m: int
    k: int
    regions_bound: int
    shared_build_seconds: float
    count_seconds: float
    total_seconds: float
    counter_calls: int
    derivative_convention: str = 'ReLU_prime(0)=0; a classical gradient requires differentiability.'
    gradient_assumption: str = ('Hidden preactivations nonzero almost everywhere is sufficient '
                               'for the integrated backpropagation field to be the gradient; not checked.')


def squared_l2_gradient(weights, biases, k, counter=ganak_counter, input_bits=None, *, selected=None):
    """Integrate F^2 and 2F*dF/dtheta via unweighted integer model counts.

    Returns parameter-shaped arrays (None for unrequested entries), individual
    absolute certificates and timings. Certificates assume exact model counts.
    Approximate counters need an additional signed-count error analysis.
    The derivative is taken before the integrand is floor-quantized; this is
    not the derivative of the piecewise-constant quantized objective.
    """
    start = perf_counter()
    circuit = compile_l2_gradient(weights, biases, k, input_bits, selected=selected)
    built = perf_counter()
    calls = 0
    def integrate(parameter):
        nonlocal calls
        query_start = perf_counter()
        problem = circuit.problem(parameter)
        query_built = perf_counter()
        if problem.known_count is None:
            count = operator.index(counter(problem.cnf))
            calls += 1
        else:
            count = problem.known_count
        counted = perf_counter()
        estimate = problem.decode(count)
        return IntegralResult(estimate, problem.error_bound, problem.grid_error_bound,
            problem.quantization_error_bound, count, problem.offset, problem.threshold_bits,
            problem.cnf.nvars, len(problem.cnf.clauses), query_built-query_start, counted-query_built)
    norm = integrate(None)
    components = [GradientComponent(p, integrate(p)) for p in circuit.selected]
    weight_gradient = [[[None for _ in row] for row in rows] for rows, _ in circuit.layers]
    bias_gradient = [[None for _ in biases] for _, biases in circuit.layers]
    for item in components:
        p = item.parameter
        if p.column is None:
            bias_gradient[p.layer][p.row] = item.integral.estimate
        else:
            weight_gradient[p.layer][p.row][p.column] = item.integral.estimate
    return L2GradientResult(norm, weight_gradient, bias_gradient, components,
        circuit.dimension, circuit.m, circuit.k, circuit.bounds.regions, built-start,
        norm.count_seconds+sum(c.integral.count_seconds for c in components),
        perf_counter()-start, calls)


def parse_parameter(text):
    fields = text.split(':')
    try:
        if fields[0] == 'bias' and len(fields) == 3:
            return Parameter(int(fields[1]), int(fields[2]))
        if fields[0] == 'weight' and len(fields) == 4:
            return Parameter(*map(int, fields[1:]))
    except ValueError:
        pass
    raise argparse.ArgumentTypeError('use bias:L:ROW or weight:L:ROW:COLUMN (zero-based)')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('network', type=Path)
    parser.add_argument('-k', type=int, required=True, help='absolute output quantization bits')
    parser.add_argument('--input-bits', type=int, help='override the conservative automatic input precision')
    parser.add_argument('--parameter', type=parse_parameter, action='append', dest='selected',
                        help='compute only this parameter (repeatable); default: all')
    parser.add_argument('--counter', help='exact counter command containing {cnf}')
    parser.add_argument('--count-regex', default=COUNT_LINE)
    parser.add_argument('--timeout', type=float)
    parser.add_argument('--success-codes', type=int, nargs='+', default=[0])
    args = parser.parse_args()
    try:
        data = json.loads(args.network.read_text(), parse_float=Decimal)
        counter = command_counter(args.counter, args.count_regex, args.timeout,
                                  args.success_codes) if args.counter else ganak_counter
        # Native counters may write progress to C stdout even at verbosity zero.
        # Keep the CLI's stdout valid JSON; this redirection is local to this process.
        sys.stdout.flush()
        saved_stdout = os.dup(1)
        try:
            os.dup2(2, 1)
            result = squared_l2_gradient(data['weights'], data['biases'], args.k, counter,
                                         args.input_bits, selected=args.selected)
            sys.stdout.flush()
        finally:
            os.dup2(saved_stdout, 1)
            os.close(saved_stdout)
        print(json.dumps(asdict(result), default=str, indent=2))
    except (OSError, ValueError, TypeError, KeyError, ZeroDivisionError, ImportError,
            RuntimeError, subprocess.TimeoutExpired) as exc:
        parser.exit(2, f'error: {exc}\n')


if __name__ == '__main__':
    main()
