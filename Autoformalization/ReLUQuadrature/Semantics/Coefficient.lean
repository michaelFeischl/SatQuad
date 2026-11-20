module

public import Autoformalization.ReLUQuadrature.Semantics.EncodeList

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Exact integer coefficients in the source's common fixed-point format. -/
def Coefficient (p : ℕ+) := {a : ℤ // |a| ≤ (2 : ℤ) ^ (p : ℕ)}

end Autoformalization.ReLUQuadrature
