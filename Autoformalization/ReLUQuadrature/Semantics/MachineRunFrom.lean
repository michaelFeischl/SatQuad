module

public import Autoformalization.ReLUQuadrature.Semantics.MachineStep

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Execute at most `fuel` instructions from a specified state. A successful
result is halted; fuel exhaustion on a running state fails. -/
def machineRunFrom (program : Program) (oracle : Oracle) : ℕ → MachineState → Option MachineState
  | 0, s => if s.halted then some s else none
  | fuel + 1, s =>
      if s.halted then some s else do
        let next ← machineStep program oracle s
        machineRunFrom program oracle fuel next

end Autoformalization.ReLUQuadrature
