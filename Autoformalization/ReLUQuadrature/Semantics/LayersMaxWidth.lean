module

public import Autoformalization.ReLUQuadrature.Semantics.LayersDepth

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Layers

/-- Largest layer width, including the current input and scalar output. -/
def maxWidth {p n : ℕ+} : Layers p n → ℕ
  | .output _ => max n 1
  | .hidden width _ tail => max n (max width tail.maxWidth)

end Autoformalization.ReLUQuadrature.Layers
