module

public import Autoformalization.ReLUQuadrature.Semantics.CountingCNFModelCount

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

def CountingCNF.encode (β : CountingCNF) : List Bool :=
  encodeNat β.numVars ++
    encodeList (fun clause : Std.Sat.CNF.Clause (Fin β.numVars) =>
      encodeList (fun literal : Fin β.numVars × Bool =>
        encodeNat literal.1.val ++ [literal.2]) clause.literals)
      β.formula.clauses.toList

end Autoformalization.ReLUQuadrature
