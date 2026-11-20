module

public import Autoformalization.ReLUQuadrature.Semantics.GateEncode

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- A topologically ordered circuit; each appended gate adds exactly one wire. -/
inductive GateChain (m : ℕ) : ℕ → Type
  | inputs : GateChain m m
  | append {n : ℕ} (previous : GateChain m n) (gate : Gate n) : GateChain m (n + 1)

end Autoformalization.ReLUQuadrature
