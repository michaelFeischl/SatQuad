module

public import Std.Sat.CNF
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.PNat.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Self-delimiting binary natural: unary bit length, terminator, then low-first bits. -/
def encodeNat (n : ℕ) : List Bool :=
  List.replicate n.bits.length true ++ [false] ++ n.bits

end Autoformalization.ReLUQuadrature
