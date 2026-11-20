module

public import Autoformalization.ReLUQuadrature.Semantics.PrescribedProblemEncoding

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Length of the unsigned binary representation, with zero represented by one bit. -/
def wordLength (n : ℕ) : ℕ := n.log2 + 1

end Autoformalization.ReLUQuadrature
