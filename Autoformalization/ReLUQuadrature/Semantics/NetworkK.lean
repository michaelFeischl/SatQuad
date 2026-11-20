module

public import Autoformalization.ReLUQuadrature.Semantics.NetworkMaxWidth

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Network

noncomputable def K (Φ : Network) : ℝ := Φ.layers.K Φ.f.val

end Autoformalization.ReLUQuadrature.Network
