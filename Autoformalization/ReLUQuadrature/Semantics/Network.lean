module

public import Autoformalization.ReLUQuadrature.Semantics.Layers

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Scalar input/output network in a single common dyadic format. -/
structure Network where
  p : ℕ+
  f : Fin ((p : ℕ) + 1)
  layers : Layers p 1

end Autoformalization.ReLUQuadrature
