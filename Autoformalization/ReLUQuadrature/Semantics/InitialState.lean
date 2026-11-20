module

public import Autoformalization.ReLUQuadrature.Semantics.MachineStateQueries

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- All memory is initially zero; no input-dependent advice is installed. -/
def initialState (input : List Bool) : MachineState where
  pc := 0
  memory := fun _ => 0
  input := input
  answer := []
  outputRev := []
  queryRev := []
  queriesRev := []
  elapsed := 0
  halted := false

end Autoformalization.ReLUQuadrature
