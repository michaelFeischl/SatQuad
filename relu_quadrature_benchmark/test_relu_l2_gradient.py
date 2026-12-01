"""Independent exact grid/dual-number checks of model-counted L2 gradients."""
import itertools
import unittest
from fractions import Fraction as F

from relu_quadrature import CNF, affine, ganak_counter, normalize
from relu_l2_gradient import (Parameter, clone_cnf, compile_l2_gradient, multiply,
                              parameters, squared_l2_gradient)


def dual_value(weights, biases, x, selected):
    """Independent forward-mode rational derivative at a single input."""
    value = list(x)
    tangent = [F(0)]*len(x)
    for l, (rows, offsets) in enumerate(zip(weights, biases)):
        new_values, new_tangents = [], []
        for i, (row, bias) in enumerate(zip(rows, offsets)):
            z = sum(F(a)*v for a, v in zip(row, value))+F(bias)
            dz = sum(F(a)*v for a, v in zip(row, tangent))
            if selected.layer == l and selected.row == i:
                dz += F(1) if selected.column is None else value[selected.column]
            if l+1 < len(weights) and z <= 0:
                z, dz = F(0), F(0)
            new_values.append(z)
            new_tangents.append(dz)
        value, tangent = new_values, new_tangents
    return value[0]**2, 2*value[0]*tangent[0]


def exact_grid(weights, biases, k, m, selected):
    d = len(weights[0][0])
    total_norm = total_gradient = 0
    for point in itertools.product(range(1 << m), repeat=d):
        norm, gradient = dual_value(weights, biases, [F(j,1 << m) for j in point], selected)
        total_norm += (norm*(1 << k)).__floor__()
        total_gradient += (gradient*(1 << k)).__floor__()
    return F(total_norm,1 << (d*m+k)), F(total_gradient,1 << (d*m+k))


class L2GradientTests(unittest.TestCase):
    def test_signed_multiplier_and_unique_extensions(self):
        cnf = CNF()
        a, b = cnf.input_word(2), cnf.input_word(2)
        left, right = affine(cnf,[a],[1],-2), affine(cnf,[b],[1],-2)
        result = multiply(cnf,left,right)
        for i,j in itertools.product(range(4),repeat=2):
            query = clone_cnf(cnf)
            for word, value in ((a,i),(b,j),(result,(i-2)*(j-2))):
                query.clauses.extend((bit if (value >> k)&1 else -bit,)
                                     for k,bit in enumerate(word.bits))
            self.assertEqual(ganak_counter(query),1,(i,j))

    def test_multilayer_signed_nondyadic_grid(self):
        w = [[[F(2,3),F(-1,2)],[-1,F(1,3)]],
             [[1,F(-2,3)],[F(-1,2),1]],
             [[F(-3,2),F(2,3)]]]
        b = [[F(-1,4),F(1,2)],[F(1,3),F(-1,4)],[F(-2,3)]]
        k,m = 3,2
        result = squared_l2_gradient(w,b,k,input_bits=m)
        self.assertEqual(len(result.components),len(parameters(normalize(w,b))))
        for component in result.components:
            expected_norm, expected_gradient = exact_grid(w,b,k,m,component.parameter)
            self.assertEqual(result.squared_norm.estimate,expected_norm)
            self.assertEqual(component.integral.estimate,expected_gradient,component.parameter)
        self.assertTrue(any(c.integral.estimate<0 for c in result.components))

    def test_affine_analytic_integral_and_gradient(self):
        # F=2*x-1 has squared norm 1/3, d/dw=1/3 and d/db=0.
        w,b = [[[2]]],[[-1]]
        result = squared_l2_gradient(w,b,8,input_bits=6)
        self.assertLess(abs(result.squared_norm.estimate-F(1,3)),F(1,64))
        self.assertLess(abs(result.weight_gradient[0][0][0]-F(1,3)),F(1,32))
        self.assertLess(abs(result.bias_gradient[0][0]),F(1,16))
        self.assertLessEqual(abs(result.squared_norm.estimate-F(1,3)),result.squared_norm.error_bound)
        for c,exact in zip(result.components,[F(1,3),F(0)]):
            self.assertLessEqual(abs(c.integral.estimate-exact),c.integral.error_bound)

    def test_relu_kink_and_continuous_reference(self):
        # F=1/4+ReLU(x-1/2); grid includes the kink, whose derivative is zero.
        w,b = [[[1]],[[1]]],[[F(-1,2)],[F(1,4)]]
        result = squared_l2_gradient(w,b,8,input_bits=5)
        exact = [F(19,48),F(1,2),F(7,48),F(3,4)]
        self.assertLess(abs(result.squared_norm.estimate-F(1,6)),F(1,32))
        for component, reference in zip(result.components,exact):
            norm,gradient = exact_grid(w,b,8,5,component.parameter)
            self.assertEqual(component.integral.estimate,gradient)
            self.assertEqual(result.squared_norm.estimate,norm)
            self.assertLess(abs(gradient-reference),F(1,16))
            self.assertLessEqual(abs(gradient-reference),component.integral.error_bound)

    def test_degenerate_relu_uses_documented_convention(self):
        # ||1+ReLU(b)||^2 is NOT differentiable at b=0.
        # Return the selected zero-at-zero field, not a purported classical derivative.
        result = squared_l2_gradient([[[0]],[[1]]],[[0],[1]],3,input_bits=2)
        self.assertEqual(result.squared_norm.estimate,1)
        self.assertEqual(result.bias_gradient,[[F(0)],[F(2)]])
        self.assertIn('requires differentiability',result.derivative_convention)

    def test_zero_field_and_unused_input_dimensions(self):
        def forbidden_counter(_):
            self.fail('identically zero integrands should not invoke a counter')
        result = squared_l2_gradient([[[0,0,0]]],[[0]],3,counter=forbidden_counter)
        self.assertEqual(result.counter_calls,0)
        self.assertEqual(result.squared_norm.estimate,0)
        self.assertEqual(result.squared_norm.error_bound,0)
        # Constant output: gradients w.r.t. zero input weights are still nonzero.
        result = squared_l2_gradient([[[0,0]]],[[-2]],3,input_bits=2)
        self.assertEqual(result.squared_norm.estimate,4)
        self.assertEqual(result.bias_gradient,[[F(-4)]])
        self.assertEqual(result.weight_gradient,[[[F(-3,2),F(-3,2)]]])

    def test_selection_default_certificate_and_independent_queries(self):
        w,b = [[[F(1,3)]]],[[F(1,4)]]
        p = Parameter(0,0)
        circuit = compile_l2_gradient(w,b,3,selected=[p])
        before = (circuit.cnf.nvars,list(circuit.cnf.clauses),list(circuit.cnf.input_variables))
        first,second = circuit.problem(),circuit.problem(p)
        self.assertEqual(before,(circuit.cnf.nvars,circuit.cnf.clauses,circuit.cnf.input_variables))
        for problem in (first,second):
            self.assertLessEqual(problem.grid_error_bound,F(1,16))
            self.assertLessEqual(problem.error_bound,F(3,16))
            self.assertEqual(len(problem.cnf.input_variables),circuit.m+problem.threshold_bits)
        result = squared_l2_gradient(w,b,3,input_bits=2,selected=[p])
        self.assertEqual(result.weight_gradient,[[[None]]])
        self.assertEqual(len(result.components),1)
        self.assertEqual(result.counter_calls,2)
        with self.assertRaises(ValueError):
            circuit.problem(Parameter(0,0,0))

    def test_eight_dimensional_normalization(self):
        # All input weights are zero, but their loss derivatives are x_j/2.
        result = squared_l2_gradient([[[0]*8]],[[F(1,4)]],4,input_bits=3)
        self.assertEqual(result.dimension,8)
        self.assertEqual(result.squared_norm.estimate,F(1,16))
        self.assertEqual(result.weight_gradient,[[[F(7,32)]*8]])
        self.assertEqual(result.bias_gradient,[[F(1,2)]])

    def test_invalid_queries_and_counts(self):
        w,b = [[[1]]],[[0]]
        for kwargs in (dict(k=0),dict(k=2,input_bits=0),dict(k=2,selected=[Parameter(3,0)]),
                       dict(k=2,selected=[Parameter(0,0),Parameter(0,0)])):
            with self.assertRaises(ValueError):
                compile_l2_gradient(w,b,**kwargs)
        query = compile_l2_gradient(w,b,2,input_bits=2).problem()
        for count in (-1,(1 << 2)*query.maximum+1):
            with self.assertRaises(ValueError):
                query.decode(count)
        with self.assertRaises(TypeError):
            query.decode(1.5)
        with self.assertRaises(TypeError):
            Parameter(0.5,0)
        with self.assertRaises(ValueError):
            Parameter(-1,0)


if __name__ == '__main__':
    unittest.main()
