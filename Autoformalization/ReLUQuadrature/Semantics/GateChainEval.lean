module

public import Autoformalization.ReLUQuadrature.Semantics.GateChain

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

def GateChain.eval {m : ℕ} :
    {n : ℕ} → GateChain m n → (Fin m → Bool) → (Fin n → Bool)
  | _, .inputs, input => input
  | n + 1, .append previous gate, input =>
      let values := previous.eval input
      fun i => if h : i.val < n then values ⟨i.val, h⟩ else gate.eval values

end Autoformalization.ReLUQuadrature
