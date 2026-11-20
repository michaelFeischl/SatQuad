module

public import Autoformalization.ReLUQuadrature.Semantics.InstructionCost

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Update one natural-addressed memory cell. -/
def MachineState.write (s : MachineState) (dst value : ℕ) : MachineState :=
  { s with memory := fun a => if a = dst then value else s.memory a }

end Autoformalization.ReLUQuadrature
