module

public import Autoformalization.ReLUQuadrature.Semantics.NetworkRealize

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Network

def depth (Φ : Network) : ℕ := Φ.layers.depth

end Autoformalization.ReLUQuadrature.Network
