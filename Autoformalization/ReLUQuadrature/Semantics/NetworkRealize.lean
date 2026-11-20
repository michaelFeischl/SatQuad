module

public import Autoformalization.ReLUQuadrature.Semantics.LayersEncode

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Network

noncomputable def realize (Φ : Network) (x : ℝ) : ℝ :=
  Φ.layers.realize Φ.f.val (fun _ => x)

end Autoformalization.ReLUQuadrature.Network
