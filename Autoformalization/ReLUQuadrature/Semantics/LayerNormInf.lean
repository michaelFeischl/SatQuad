module

public import Autoformalization.ReLUQuadrature.Semantics.LayerRealize

/-! Frozen semantic declaration for the ReLU quadrature campaign. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature.Layer

/-- Maximal absolute row sum, with the dyadic denominator. -/
noncomputable def normInf {p n m : ℕ+} (A : Layer p n m) (f : ℕ) : ℝ :=
  (Finset.univ.sup fun i : Fin (m : ℕ) =>
    ∑ j : Fin (n : ℕ),
      (⟨|(A.weight i j).val / (2 : ℝ) ^ f|, abs_nonneg _⟩ : NNReal) : NNReal)

end Autoformalization.ReLUQuadrature.Layer
