module

public import Autoformalization.ReLUQuadrature.Semantics.NetworkGridValue

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Network

/-- Integer floor from equation (1), with no clipping or output-range fallback. -/
noncomputable def gridFloor (Φ : Network) (m k : ℕ) (j : Fin (2 ^ m)) : ℤ :=
  ⌊(2 : ℝ) ^ k * Φ.gridValue m j⌋

end Autoformalization.ReLUQuadrature.Network
