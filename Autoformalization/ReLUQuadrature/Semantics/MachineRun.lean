module

public import Autoformalization.ReLUQuadrature.Semantics.MachineRunFrom

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Execute a fixed finite program on its actual binary input and zero memory. -/
def machineRun (program : Program) (oracle : Oracle) (fuel : ℕ)
    (input : List Bool) : Option MachineState :=
  machineRunFrom program oracle fuel (initialState input)

end Autoformalization.ReLUQuadrature
