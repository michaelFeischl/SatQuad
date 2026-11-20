module

public import Autoformalization.ReLUQuadrature.Semantics.LayersR

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Layers

/-- Tagged, self-delimiting layer records in evaluation order. -/
def encode {p n : ℕ+} : Layers p n → List Bool
  | .output A => [false] ++ A.encode
  | .hidden width A tail => [true] ++ encodeNat width ++ A.encode ++ tail.encode

end Autoformalization.ReLUQuadrature.Layers
