module

public import Autoformalization.ReLUQuadrature.Semantics.NetworkChosenPrecision

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Network

/-- Exact real grid value; the precision may be zero. -/
noncomputable def gridValue (Φ : Network) (m : ℕ) (j : Fin (2 ^ m)) : ℝ :=
  Φ.realize ((j : ℕ) / (2 : ℝ) ^ m)

end Autoformalization.ReLUQuadrature.Network
