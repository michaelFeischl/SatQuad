module

public import Autoformalization.ReLUQuadrature.Semantics.GateChainEncode

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- All m inputs are declared, even if no output refers to some of them. -/
structure BooleanCircuit (m k : ℕ) where
  wires : ℕ
  chain : GateChain m wires
  outputs : Fin k → Fin wires

end Autoformalization.ReLUQuadrature
