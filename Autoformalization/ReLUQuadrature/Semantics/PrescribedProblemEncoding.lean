module

public import Autoformalization.ReLUQuadrature.Semantics.ProblemEncoding

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- The prescribed-precision algorithm receives k and parameters, and computes m itself. -/
def prescribedProblemEncoding (Φ : Network) (k : ℕ) : List Bool :=
  encodeNat k ++ Φ.encode

end Autoformalization.ReLUQuadrature
