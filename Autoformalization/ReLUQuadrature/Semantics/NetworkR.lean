module

public import Autoformalization.ReLUQuadrature.Semantics.NetworkK

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Network

def R (Φ : Network) : ℕ := Φ.layers.R

end Autoformalization.ReLUQuadrature.Network
