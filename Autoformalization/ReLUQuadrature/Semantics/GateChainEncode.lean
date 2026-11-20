module

public import Autoformalization.ReLUQuadrature.Semantics.GateChainGateCount

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

def GateChain.encode {m : ℕ} : {n : ℕ} → GateChain m n → List Bool
  | _, .inputs => []
  | _, .append previous gate => previous.encode ++ gate.encode

end Autoformalization.ReLUQuadrature
