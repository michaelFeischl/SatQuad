module

public import Autoformalization.ReLUQuadrature.Semantics.Program

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- The only external operations: a deterministic answer and its charged cost. -/
structure Oracle where
  answer : List Bool → List Bool
  cost : List Bool → ℕ

end Autoformalization.ReLUQuadrature
