module

public import Autoformalization.ReLUQuadrature.Semantics.EncodeNat

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- The sign precedes the self-delimiting absolute value. -/
def encodeInt (z : ℤ) : List Bool :=
  [decide (z < 0)] ++ encodeNat z.natAbs

end Autoformalization.ReLUQuadrature
