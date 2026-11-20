module

public import Autoformalization.ReLUQuadrature.Semantics.MachineStateOutputBits

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Read the actual oracle queries in chronological order. -/
def MachineState.queries (s : MachineState) : List (List Bool) := s.queriesRev.reverse

end Autoformalization.ReLUQuadrature
