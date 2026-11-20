module

public import Autoformalization.ReLUQuadrature.Semantics.NetworkR

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Network

noncomputable def D (Φ : Network) : ℝ := min (Φ.K / 2) Φ.R

end Autoformalization.ReLUQuadrature.Network
