module

public import Autoformalization.ReLUQuadrature.Semantics.GateChainEval

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

def GateChain.gateCount {m : ℕ} : {n : ℕ} → GateChain m n → ℕ
  | _, .inputs => 0
  | _, .append previous _ => previous.gateCount + 1

end Autoformalization.ReLUQuadrature
