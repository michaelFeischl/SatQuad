module

public import Autoformalization.ReLUQuadrature.Semantics.LayerEncode

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Layers

/-- Exact evaluation; the terminal scalar affine map has no ReLU. -/
noncomputable def realize {p n : ℕ+} (f : ℕ) :
    Layers p n → (Fin (n : ℕ) → ℝ) → ℝ
  | .output A, x => A.realize f x 0
  | .hidden _ A tail, x => tail.realize f (fun i => max 0 (A.realize f x i))

end Autoformalization.ReLUQuadrature.Layers
