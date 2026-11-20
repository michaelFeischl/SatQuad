module

public import Autoformalization.ReLUQuadrature.Semantics.MachineState

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Read the actual emitted output in chronological order. -/
def MachineState.outputBits (s : MachineState) : List Bool := s.outputRev.reverse

end Autoformalization.ReLUQuadrature
