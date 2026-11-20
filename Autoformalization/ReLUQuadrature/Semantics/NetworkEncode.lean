module

public import Autoformalization.ReLUQuadrature.Semantics.NetworkIntegral

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Network

/-- Finite binary input record: common format, then all layer records. -/
def encode (Φ : Network) : List Bool :=
  encodeNat Φ.p ++ encodeNat Φ.f.val ++ Φ.layers.encode

end Autoformalization.ReLUQuadrature.Network
