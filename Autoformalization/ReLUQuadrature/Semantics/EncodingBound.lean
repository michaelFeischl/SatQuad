module

public import Autoformalization.ReLUQuadrature.Semantics.QuadratureEncoding

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Literal source binary-encoding length bound. -/
noncomputable def encodingBound (C S : ℕ) : ℕ :=
  ⌈(C : ℝ) * S * Real.logb 2 (2 + S)⌉₊

end Autoformalization.ReLUQuadrature
