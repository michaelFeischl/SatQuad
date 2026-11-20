module

public import Autoformalization.ReLUQuadrature.Semantics.Network

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Layer

/-- The exact affine formula, without ReLU. -/
noncomputable def realize {p n m : ℕ+} (A : Layer p n m) (f : ℕ)
    (x : Fin (n : ℕ) → ℝ) (i : Fin (m : ℕ)) : ℝ :=
  (A.bias i).val / (2 : ℝ) ^ f +
    ∑ j : Fin (n : ℕ), (A.weight i j).val / (2 : ℝ) ^ f * x j

end Autoformalization.ReLUQuadrature.Layer
