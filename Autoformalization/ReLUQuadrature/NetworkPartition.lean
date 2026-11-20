module

public import Autoformalization.ReLUQuadrature.AffineRefinement
public import Autoformalization.ReLUQuadrature.PartitionGlue

/-! The actual finite ReLU network has at most the literal hidden-width product of affine cells. -/

public section

namespace Autoformalization.ReLUQuadrature

/-- Any affine vector input on a cell is sent to at most R affine scalar output cells. -/
theorem Layers.exists_affine_partition {p n : ℕ+} (N : Layers p n) (f : ℕ) :
    ∀ (F : ℝ → Fin (n : ℕ) → ℝ) (a b : ℝ), a ≤ b →
      (∀ j, AffineOnInterval (fun x => F x j) a b) →
      ∃ P : AffinePartition (fun x (_ : Fin 1) => N.realize f (F x)) a b,
        P.numPieces ≤ N.R := by
  induction N with
  | output A =>
    intro F a b hab hF
    exact ⟨AffinePartition.oneCell _ a b hab
      (fun _ => A.affineOnInterval_realize f F a b hF 0), le_rfl⟩
  | hidden width A tail ih =>
    intro F a b hab hF
    let H : ℝ → Fin (width : ℕ) → ℝ := fun x j => max 0 (A.realize f (F x) j)
    obtain ⟨P, hP⟩ := A.exists_relu_affine_partition f F a b hab hF
    have hcell (i : Fin P.numPieces) :
        ∃ Q : AffinePartition (fun x (_ : Fin 1) => tail.realize f (H x))
          (P.point i.castSucc) (P.point i.succ), Q.numPieces ≤ tail.R :=
      ih H _ _ (P.monotone_point (Fin.castSucc_le_succ i)) (P.affine_cell i)
    obtain ⟨Q, hQ⟩ := P.exists_refinement tail.R hcell
    exact ⟨Q, hQ.trans (Nat.mul_le_mul_right tail.R hP)⟩

/-- The network's literal scalar input gives a partition with at most its exact R cells. -/
theorem Network.exists_affine_partition (Φ : Network) (a b : ℝ) (hab : a ≤ b) :
    ∃ P : AffinePartition (fun x (_ : Fin 1) => Φ.realize x) a b,
      P.numPieces ≤ Φ.R := by
  apply Φ.layers.exists_affine_partition Φ.f.val (fun x _ => x) a b hab
  intro j
  exact ⟨1, 0, fun x _ _ => by simp only [one_mul, add_zero]⟩

/-- In particular, the source integration interval has at most R affine pieces. -/
theorem Network.exists_unitInterval_affine_partition (Φ : Network) :
    ∃ P : AffinePartition (fun x (_ : Fin 1) => Φ.realize x) 0 1,
      P.numPieces ≤ Φ.R := Φ.exists_affine_partition 0 1 zero_le_one

end Autoformalization.ReLUQuadrature
