module

public import Autoformalization.ReLUQuadrature.Semantics.NetworkS

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Network

def chosenPrecision (Φ : Network) (k : ℕ) : ℕ :=
  k + 1 + Nat.clog 2 Φ.R

end Autoformalization.ReLUQuadrature.Network
