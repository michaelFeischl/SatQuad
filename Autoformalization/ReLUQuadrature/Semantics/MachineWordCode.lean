module

public import Autoformalization.ReLUQuadrature.Semantics.WordLength

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Self-delimiting word transfer: unary bit length, terminator, low-first bits. -/
def machineWordCode (n : ℕ) : List Bool :=
  List.replicate n.bits.length true ++ [false] ++ n.bits

end Autoformalization.ReLUQuadrature
