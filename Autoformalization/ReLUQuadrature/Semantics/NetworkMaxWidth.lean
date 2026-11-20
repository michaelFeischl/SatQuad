module

public import Autoformalization.ReLUQuadrature.Semantics.NetworkDepth

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Network

def maxWidth (Φ : Network) : ℕ := Φ.layers.maxWidth

end Autoformalization.ReLUQuadrature.Network
