module

public import Autoformalization.ReLUQuadrature.Semantics.Layer

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- A nonempty sequence: every hidden affine layer has ReLU, the output is affine. -/
inductive Layers (p : ℕ+) : ℕ+ → Type
  | output {n : ℕ+} (layer : Layer p n 1) : Layers p n
  | hidden {n : ℕ+} (width : ℕ+) (layer : Layer p n width)
      (tail : Layers p width) : Layers p n

end Autoformalization.ReLUQuadrature
