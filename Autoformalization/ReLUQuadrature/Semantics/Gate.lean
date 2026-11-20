module

public import Autoformalization.ReLUQuadrature.Semantics.NetworkEncode

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- A Boolean gate can only refer to already-existing wires. -/
inductive Gate (n : ℕ) where
  | fixed (value : Bool)
  | not (wire : Fin n)
  | and (left right : Fin n)

end Autoformalization.ReLUQuadrature
