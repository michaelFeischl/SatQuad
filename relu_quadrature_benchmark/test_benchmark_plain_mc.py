"""Check MC evaluation against a closed-form triangular-wave oracle."""
import unittest
import numpy as np

from benchmark_approxmc import network
from benchmark_plain_mc import timed_mc
from network_utils import Network, evaluate


class PlainMCTests(unittest.TestCase):
    def test_dense_mc_matches_independent_wave_formula(self):
        for width, depth in ((16,1),(32,3),(128,1),(16,8)):
            seed, samples = [81,width,depth], 257
            x=np.random.default_rng(seed).random((samples,8))
            n=width//16
            for _ in range(depth):
                x=1-np.abs(2*((n*x)%1)-1)
            expected=float((1/8+x.mean(axis=1)/2).mean())
            result=timed_mc(*network(width,depth),samples,seed)
            self.assertAlmostEqual(result['estimate'],expected,places=13)
            self.assertAlmostEqual(result['relative_error'],abs(expected-3/8)/(3/8),places=13)
            self.assertGreater(result['seconds'],0)

    def test_variance_from_piecewise_linear_integration(self):
        for block,depth in ((2,1),(4,3),(2,8)):
            w,b=network(block,depth,dimension=1)
            x=np.linspace(0,1,block**depth+1)
            y=evaluate(x[:,None],Network(w,b).arrays())
            second=float(np.sum(np.diff(x)*(y[:-1]**2+y[:-1]*y[1:]+y[1:]**2)/3))
            variance=(second-(3/8)**2)/8
            self.assertAlmostEqual(variance,1/384,places=14)
            self.assertAlmostEqual(variance/(3/8)**2,1/54,places=14)


if __name__=='__main__':
    unittest.main()
