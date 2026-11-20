module

public import Autoformalization.ReLUQuadrature.Semantics.GateEval

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Tagged gate record with self-delimiting indices. -/
def Gate.encode {n : ℕ} : Gate n → List Bool
  | .fixed b => [false, false, b]
  | .not i => [false, true] ++ encodeNat i.val
  | .and i j => [true, false] ++ encodeNat i.val ++ encodeNat j.val

end Autoformalization.ReLUQuadrature
