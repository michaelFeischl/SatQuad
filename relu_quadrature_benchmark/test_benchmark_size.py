"""Check the 8D family against independent quadrature and a small tensor grid."""
import itertools
import unittest
from fractions import Fraction as F

import numpy as np

from benchmark_size import DIMENSION, integral, network, output_bits, widths
from network_utils import Network, evaluate
from relu_quadrature import approximate, build_problem


class SizeBenchmarkTests(unittest.TestCase):
    def test_integrals_by_piecewise_trapezoids(self):
        for level in range(7):
            w, b = network(level)
            layers = Network(w, b).arrays()
            # Additive coordinate slices: integrating their sum counts the
            # common value F(0) eight times, so subtract seven copies.
            total = F(0)
            for axis, n in enumerate(widths(level)):
                knots = [F(0), *[F(2*i+1, 2*n) for i in range(n)], F(1)]
                x = np.zeros((len(knots), DIMENSION))
                x[:, axis] = list(map(float, knots))
                y = list(map(F.from_float, evaluate(x, layers)))
                total += sum((right-left)*(a+c)/2 for left, right, a, c
                             in zip(knots, knots[1:], y, y[1:]))
            total -= (DIMENSION-1) * F(1, 8)
            self.assertEqual(total, integral(level))
            problem = build_problem(w, b, output_bits(F(1, 10)))
            self.assertEqual(problem.input_bits, 7)
            self.assertLessEqual(problem.error_bound / total, F(1, 10))

    def test_exact_eight_dimensional_grid_counts(self):
        grid = np.array(list(itertools.product(range(4), repeat=DIMENSION)), dtype=float) / 4
        for level in (0, 1, 2):
            w, b = network(level)
            values = evaluate(grid, Network(w, b).arrays())
            expected = int(np.floor(4 * values).sum())
            result = approximate(w, b, k=2, input_bits=2)
            self.assertEqual(result.count, expected)
            self.assertLessEqual(abs(result.estimate-integral(level)), result.error_bound)


if __name__ == '__main__':
    unittest.main()
