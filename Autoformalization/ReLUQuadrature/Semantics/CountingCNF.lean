module

public import Autoformalization.ReLUQuadrature.Semantics.BitsValue

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- The variable carrier includes every declared variable, independently of occurrence. -/
structure CountingCNF where
  numVars : ℕ
  formula : Std.Sat.CNF (Fin numVars)

end Autoformalization.ReLUQuadrature
