module

public import Autoformalization.ReLUQuadrature.Semantics.EncodeInt

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- A length prefix precedes the encodings of every list element. -/
def encodeList {α : Type} (encode : α → List Bool) (xs : List α) : List Bool :=
  encodeNat xs.length ++ xs.flatMap encode

end Autoformalization.ReLUQuadrature
