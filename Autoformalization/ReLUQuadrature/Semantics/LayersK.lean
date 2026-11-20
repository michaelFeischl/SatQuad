module

public import Autoformalization.ReLUQuadrature.Semantics.LayersMaxWidth

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Layers

/-- Product of all affine weight matrix norms. -/
noncomputable def K {p n : ℕ+} (f : ℕ) : Layers p n → ℝ
  | .output A => A.normInf f
  | .hidden _ A tail => A.normInf f * tail.K f

end Autoformalization.ReLUQuadrature.Layers
