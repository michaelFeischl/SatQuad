module

public import Autoformalization.ReLUQuadrature.Semantics.Quadrature

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Integer numerator and positive denominator, valid also when m=k=0. -/
def quadratureEncoding (β : CountingCNF) (m k : ℕ) : List Bool :=
  encodeNat (2 * β.modelCount + 2 ^ m) ++ encodeNat (2 ^ (m + k + 1))

end Autoformalization.ReLUQuadrature
