module

public import Autoformalization.ReLUQuadrature.Semantics.CountingCNF

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

def CountingCNF.modelCount (β : CountingCNF) : ℕ :=
  (Finset.univ.filter (fun a : Fin β.numVars → Bool => β.formula.eval a = true)).card

end Autoformalization.ReLUQuadrature
