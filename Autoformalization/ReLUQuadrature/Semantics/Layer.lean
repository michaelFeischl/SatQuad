module

public import Autoformalization.ReLUQuadrature.Semantics.Coefficient

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- An affine layer with positive input and output widths. -/
structure Layer (p n m : ℕ+) where
  weight : Fin (m : ℕ) → Fin (n : ℕ) → Coefficient p
  bias : Fin (m : ℕ) → Coefficient p

end Autoformalization.ReLUQuadrature
