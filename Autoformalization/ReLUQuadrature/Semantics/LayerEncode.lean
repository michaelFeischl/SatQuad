module

public import Autoformalization.ReLUQuadrature.Semantics.LayerNormInf

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Layer

/-- Row-major weights followed by biases; widths are explicit binary records. -/
def encode {p n m : ℕ+} (A : Layer p n m) : List Bool :=
  encodeNat n ++ encodeNat m ++
    encodeList (encodeList encodeInt)
      (List.ofFn fun i : Fin (m : ℕ) =>
        List.ofFn fun j : Fin (n : ℕ) => (A.weight i j).val) ++
    encodeList encodeInt (List.ofFn fun i : Fin (m : ℕ) => (A.bias i).val)

end Autoformalization.ReLUQuadrature.Layer
