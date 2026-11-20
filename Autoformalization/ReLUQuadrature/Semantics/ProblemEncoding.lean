module

public import Autoformalization.ReLUQuadrature.Semantics.EncodingBound

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Precision fields precede the self-delimiting parameter record. -/
def problemEncoding (Φ : Network) (m k : ℕ) : List Bool :=
  encodeNat m ++ encodeNat k ++ Φ.encode

end Autoformalization.ReLUQuadrature
