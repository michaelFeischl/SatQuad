module

public import Autoformalization.ReLUQuadrature.Semantics.NetworkD

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Network

def B (Φ : Network) (m : ℕ) : ℕ :=
  m + 2 + Φ.depth * ((Φ.p : ℕ) + Nat.clog 2 (Φ.maxWidth + 1))

end Autoformalization.ReLUQuadrature.Network
