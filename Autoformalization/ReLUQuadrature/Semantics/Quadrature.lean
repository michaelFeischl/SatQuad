module

public import Autoformalization.ReLUQuadrature.Semantics.CountingCNFEncode

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- The corrected quadrature, with no endpoint or zero-precision exception. -/
noncomputable def quadrature (β : CountingCNF) (m k : ℕ) : ℝ :=
  (β.modelCount : ℝ) / (2 : ℝ) ^ (m + k) + 1 / (2 : ℝ) ^ (k + 1)

end Autoformalization.ReLUQuadrature
