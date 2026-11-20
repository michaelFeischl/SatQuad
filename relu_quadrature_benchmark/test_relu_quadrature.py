"""Small-grid checks for tensor normalization, independent inputs and rounding."""
import itertools
import unittest
from fractions import Fraction as F

from relu_quadrature import approximate, build_problem


def grid_count(weights, biases, k, m, rounding):
    n = 2 ** m
    total = 0
    for indices in itertools.product(range(n), repeat=len(weights[0][0])):
        x = [F(j, n) for j in indices]
        for i, (matrix, offsets) in enumerate(zip(weights, biases)):
            x = [sum(a * xj for a, xj in zip(row, x)) + b for row, b in zip(matrix, offsets)]
            if i < len(weights) - 1:
                x = [max(0, y) for y in x]
        total += int(2 ** k * x[0] + (F(1, 2) if rounding == "nearest" else 0))
    return total


class CubeQuadratureTests(unittest.TestCase):
    def test_counts_on_tensor_grid(self):
        for d in (1, 2, 3):
            # Signed, non-dyadic weights, an actual kink, and mixed coordinates.
            w = [[[F((-1) ** j, 3) for j in range(d)], [F(1, 4)] * d],
                 [[F(1, 4), F(1, 2)]]]
            b = [[F(-1, 7), 0], [F(1, 8)]]
            for mode in ("floor", "nearest"):
                with self.subTest(d=d, mode=mode):
                    r = approximate(w, b, 2, input_bits=3, rounding=mode)
                    count = grid_count(w, b, 2, 3, mode)
                    self.assertEqual(r.dimension, d)
                    self.assertEqual(r.count, count)
                    self.assertEqual(r.estimate, F(count, 2 ** (3 * d + 2)))

    def test_unused_coordinates_and_rounding_endpoints(self):
        w = [[[0, 0, 0]]]
        for value, expected in [(0, 0), (F(1, 8), F(1, 4)), (F(15, 16), 1)]:
            r = approximate(w, [[value]], 2, rounding="nearest")
            self.assertEqual(r.estimate, expected)
        for value, expected in [(0, 0), (F(1, 8), 0), (F(15, 16), F(3, 4))]:
            r = approximate(w, [[value]], 2)
            self.assertEqual(r.estimate, expected)
            self.assertLessEqual(abs(r.estimate - value), r.error_bound)

    def test_default_grid_bound(self):
        # F=max(x,y), realized with two hidden neurons.
        w, b = [[[1, -1], [0, 1]], [[1, 1]]], [[0, 0], [0]]
        for mode in ("nearest", "floor"):
            r = approximate(w, b, 3, rounding=mode)
            self.assertLessEqual(abs(r.estimate - F(2, 3)), r.error_bound)
            certified = F(1, 8) if mode == "nearest" else F(3, 16)
            self.assertLessEqual(r.error_bound, certified)

    def test_invalid_dimensions_and_count(self):
        for weights, biases in [([[[]]], [[0]]), ([[[1, 2], [1]]], [[0, 0]]),
                                ([[[1, 2]], [[1, 2]]], [[0], [0]])]:
            with self.assertRaises(ValueError):
                build_problem(weights, biases, 2)
        for mode in ("nearest", "floor"):
            with self.assertRaises(ValueError):
                approximate([[[0, 0]]], [[0]], 2, counter=lambda _: 65, rounding=mode)


if __name__ == "__main__":
    unittest.main()
