module

public import Autoformalization.ReLUQuadrature.Semantics.BooleanCircuit

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

def BooleanCircuit.eval {m k : ℕ} (c : BooleanCircuit m k)
    (input : Fin m → Bool) (i : Fin k) : Bool :=
  c.chain.eval input (c.outputs i)

end Autoformalization.ReLUQuadrature
