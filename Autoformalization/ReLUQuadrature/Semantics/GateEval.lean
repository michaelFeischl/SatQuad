module

public import Autoformalization.ReLUQuadrature.Semantics.Gate

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- The literal Boolean semantics of the three bounded-fan-in gate kinds. -/
def Gate.eval {n : ℕ} (g : Gate n) (v : Fin n → Bool) : Bool :=
  match g with
  | .fixed b => b
  | .not i => !(v i)
  | .and i j => v i && v j

end Autoformalization.ReLUQuadrature
