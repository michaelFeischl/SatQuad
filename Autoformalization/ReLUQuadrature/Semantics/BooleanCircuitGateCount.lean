module

public import Autoformalization.ReLUQuadrature.Semantics.BooleanCircuitEval

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

def BooleanCircuit.gateCount {m k : ℕ} (c : BooleanCircuit m k) : ℕ :=
  c.chain.gateCount

end Autoformalization.ReLUQuadrature
