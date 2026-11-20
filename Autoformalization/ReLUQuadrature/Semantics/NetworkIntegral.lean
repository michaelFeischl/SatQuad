module

public import Autoformalization.ReLUQuadrature.Semantics.NetworkGridFloor

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Network

noncomputable def integral (Φ : Network) : ℝ :=
  ∫ x in (0 : ℝ)..1, Φ.realize x

end Autoformalization.ReLUQuadrature.Network
