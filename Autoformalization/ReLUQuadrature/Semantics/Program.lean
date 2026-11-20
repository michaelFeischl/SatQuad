module

public import Autoformalization.ReLUQuadrature.Semantics.Instruction

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- A program is finite data, fixed before its input is supplied. -/
abbrev Program := List Instruction

end Autoformalization.ReLUQuadrature
