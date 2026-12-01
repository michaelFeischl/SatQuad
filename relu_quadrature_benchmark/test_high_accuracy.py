"""Check the fast reference and prevent screening/timeout selection bias."""
import unittest

from benchmark_approxmc import grid_reference
from benchmark_high_accuracy import exact_grid
from plot_high_accuracy import comparisons, summarize


class HighAccuracyTests(unittest.TestCase):
    def test_closed_form_reference_against_integer_convolution(self):
        for k in (4,5,6,7):
            self.assertEqual(exact_grid(k),grid_reference(k))
        with self.assertRaises(ValueError):
            exact_grid(3)

    def test_screening_and_incomplete_validation_are_excluded(self):
        base=dict(method='approxmc',k='8',epsilon='.1',samples='',
                  quadrature_relative_error='.0048828125',seconds='2',status='ok')
        rows=[base|dict(phase='screen',relative_error='0'),
              base|dict(phase='validation',relative_error='.03'),
              base|dict(phase='validation',relative_error='.04')]
        record=summarize(rows,{'approxmc':2,'mc':2})[0]
        self.assertAlmostEqual(record['relative_rmse'],(.03**2/2+.04**2/2)**.5)
        self.assertEqual(record['trials'],2)
        rows[-1]|=dict(status='timeout',seconds='',relative_error='')
        record=summarize(rows,{'approxmc':2,'mc':2})[0]
        self.assertFalse(record['complete'])
        self.assertEqual(record['relative_rmse'],'')

    def test_crossover_requires_strict_improvement_in_both(self):
        a=dict(method='approxmc',complete=True,median_seconds=3,relative_rmse=.02)
        fast_mc=dict(method='mc',complete=True,median_seconds=1,relative_rmse=.01)
        wins,beaten=comparisons([a,fast_mc])
        self.assertEqual(wins,[])
        self.assertEqual(beaten,[a])
        slow_mc=fast_mc|dict(median_seconds=4,relative_rmse=.03)
        wins,beaten=comparisons([a,slow_mc])
        self.assertEqual(wins,[(a,slow_mc)])
        self.assertEqual(beaten,[])
        self.assertEqual(comparisons([a,slow_mc|dict(relative_rmse=.02)])[0],[])


if __name__=='__main__':
    unittest.main()
