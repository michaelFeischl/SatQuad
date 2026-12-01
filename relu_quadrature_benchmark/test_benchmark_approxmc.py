"""Independent checks of the reference, circuit projection and approximate counter."""
import itertools
import unittest
from fractions import Fraction as F

import numpy as np

from benchmark_approxmc import count_approxmc, grid_reference, network, precisions, trial
from network_utils import Network, evaluate
from relu_quadrature import build_problem, ganak_counter


class ApproxMCBenchmarkTests(unittest.TestCase):
    def test_exact_integral_and_real_depth(self):
        for block in (2, 4, 8):
            for depth in (1, 2, 3):
                w, b = network(block, depth, dimension=1)
                # All linear pieces have endpoints on this mesh; trapezoids exact.
                x = np.linspace(0, 1, block**depth + 1)[:, None]
                y = evaluate(x, Network(w, b).arrays())
                self.assertEqual(float(np.trapezoid(y, x[:, 0])), 3/8)
                self.assertEqual(float(y.min()), 1/8)
                self.assertEqual(float(y.max()), 5/8)
                self.assertEqual(len(w)-1, depth)
                self.assertEqual(np.count_nonzero(np.diff(y) > 0), block**depth//2)

    def test_grid_oracle_and_projected_count(self):
        for dimension, block, depth in ((1, 2, 1), (1, 4, 2), (2, 2, 2)):
            k = 3
            width = dimension*block
            m = precisions(width, depth, k, dimension)
            w, b = network(width, depth, dimension)
            x = np.array(list(itertools.product(range(1 << m), repeat=dimension))) / (1 << m)
            y = evaluate(x, Network(w, b).arrays())
            count = int(np.floor((1 << k)*y).sum())
            self.assertEqual(F(count, 1 << (dimension*m+k)), grid_reference(k, dimension))
            cnf = build_problem(w, b, k, input_bits=m).cnf
            self.assertEqual(len(cnf.input_variables), dimension*m+k)
            self.assertEqual(ganak_counter(cnf), count)
            # Small enough to be counted exactly without probabilistic hashing.
            got = count_approxmc(cnf, epsilon=0.01, delta=0.1, seed=17)
            self.assertEqual(got, count)

    def test_timeout_preserves_censoring(self):
        job = dict(width=16, depth=1, k=3, m=4, method='approxmc',
                   epsilon=0.8, delta=0.2, solver_seed=17, grid_reference=str(grid_reference(3)))
        result = trial(job, 0.001)
        self.assertEqual(result['status'], 'timeout')
        self.assertNotIn('seconds', result)
        self.assertNotIn('relative_error', result)


if __name__ == '__main__':
    unittest.main()
