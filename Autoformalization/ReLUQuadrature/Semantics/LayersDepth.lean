module

public import Autoformalization.ReLUQuadrature.Semantics.LayersRealize

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Layers

/-- Number of affine maps, including the terminal output map. -/
def depth {p n : ℕ+} : Layers p n → ℕ
  | .output _ => 1
  | .hidden _ _ tail => tail.depth + 1

end Autoformalization.ReLUQuadrature.Layers
