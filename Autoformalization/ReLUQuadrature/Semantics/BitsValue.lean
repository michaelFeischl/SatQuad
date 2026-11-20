module

public import Autoformalization.ReLUQuadrature.Semantics.BooleanCircuitEncode

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- The source reads fixed-width input and output words most-significant-bit first. -/
def bitsValue {m : ℕ} (b : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if b i then 2 ^ (m - 1 - i.val) else 0

end Autoformalization.ReLUQuadrature
