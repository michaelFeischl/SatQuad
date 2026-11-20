module

public import Autoformalization.ReLUQuadrature.Semantics.LayersK

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Layers

/-- Product of one plus every hidden width; no hidden layers gives one. -/
def R {p n : ℕ+} : Layers p n → ℕ
  | .output _ => 1
  | .hidden width _ tail => ((width : ℕ) + 1) * tail.R

end Autoformalization.ReLUQuadrature.Layers
