module

public import Autoformalization.ReLUQuadrature.Semantics.NetworkB

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Network

def S (Φ : Network) (m : ℕ) : ℕ :=
  Φ.depth * Φ.maxWidth ^ 2 * (Φ.p : ℕ) * Φ.B m

end Autoformalization.ReLUQuadrature.Network
