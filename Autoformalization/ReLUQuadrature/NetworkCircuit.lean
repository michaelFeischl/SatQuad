module

public import Autoformalization.ReLUQuadrature.LayerCircuit
public import Autoformalization.ReLUQuadrature.WordGates
public import Autoformalization.ReLUQuadrature.GridInputCircuit
public import Autoformalization.ReLUQuadrature.Semantics.NetworkS

/-! Literal bounded-width affine/ReLU network evaluation circuits. -/

public section

namespace Autoformalization.ReLUQuadrature

namespace BooleanCircuit

/-- Apply the literal signed ReLU mask independently to each word block. -/
@[expose] def reluBatch (n B : ℕ) : BooleanCircuit (n * B) (n * B) :=
  batch (n * B) B n (fun i => (reluMask B).compose (project (wordWire i)))

theorem reluBatch_gateCount_le (n B : ℕ) : (reluBatch n B).gateCount ≤ n * (B + 1) := by
  rw [reluBatch, batch_gateCount]
  simp only [compose_gateCount, project_gateCount, Nat.zero_add]
  calc
    _ ≤ ∑ _i : Fin n, (B + 1) := Finset.sum_le_sum fun _ _ => reluMask_gateCount B
    _ = _ := by simp

theorem eval_reluBatch (n B : ℕ) (hB : 0 < B) (u : Fin n → ℤ)
    (hlo : ∀ i, -(2 : ℤ) ^ (B - 1) ≤ u i)
    (hhi : ∀ i, u i < (2 : ℤ) ^ (B - 1)) :
    (reluBatch n B).eval (packedSignedBits B u) =
      packedSignedBits B (fun i => max 0 (u i)) := by
  funext k
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv : Fin n × Fin B ≃ Fin (n * B)).surjective k
  have hw : inputWord ((reluBatch n B).eval (packedSignedBits B u)) i =
      signedBits B (max 0 (u i)) := by
    rw [reluBatch, eval_batch_word, eval_compose]
    change (reluMask B).eval (inputWord (packedSignedBits B u) i) = _
    rw [inputWord_packedSignedBits]
    rw [← signedBits_signedValue ((reluMask B).eval (signedBits B (u i))),
      signedValue_reluMask, signedValue_signedBits B hB _ (hlo i) (hhi i)]
  change inputWord ((reluBatch n B).eval (packedSignedBits B u)) i j =
    inputWord (packedSignedBits B (fun i => max 0 (u i))) i j
  rw [inputWord_packedSignedBits]
  exact congrFun hw j

theorem reluBatch_gateCount_le_square (p : ℕ+) (n W B : ℕ)
    (hn : n ≤ W) (hW : 0 < W) (hB : 0 < B) :
    (reluBatch n B).gateCount ≤ 2 * (W ^ 2 * (p : ℕ) * B) := by
  have hWW : W ≤ W ^ 2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right W hW
  have hnW : n ≤ W ^ 2 * (p : ℕ) := hn.trans
    (hWW.trans (Nat.le_mul_of_pos_right (W ^ 2) p.pos))
  have hnB : n * B ≤ W ^ 2 * (p : ℕ) * B := Nat.mul_le_mul_right B hnW
  have hnn : n ≤ n * B := Nat.le_mul_of_pos_right n hB
  have h := reluBatch_gateCount_le n B
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

end BooleanCircuit

namespace Layer

theorem circuit_gateCount_le_square {p n m : ℕ+} (A : Layer p n m)
    (q B W : ℕ) (hB : 0 < B) (hn : (n : ℕ) ≤ W) (hm : (m : ℕ) ≤ W) :
    (A.circuit q B).gateCount ≤ 100 * (W ^ 2 * (p : ℕ) * B) := by
  have hprod : (n : ℕ) * (m : ℕ) ≤ W ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hn hm
  exact (A.circuit_gateCount_le q B hB).trans
    (Nat.mul_le_mul_left 100 (Nat.mul_le_mul_right B (Nat.mul_le_mul_right (p : ℕ) hprod)))

end Layer

namespace Layers
open BooleanCircuit

/-- Actual layer circuits with hidden ReLU masks; the final affine output selects its single word. -/
@[expose] def circuit {p n : ℕ+} (N : Layers p n) (f q B : ℕ) :
    BooleanCircuit ((n : ℕ) * B) B :=
  match N with
  | .output A => (project (wordWire (0 : Fin ((1 : ℕ+) : ℕ)))).compose (A.circuit q B)
  | .hidden width A tail =>
      (tail.circuit f (q + f) B).compose ((reluBatch width B).compose (A.circuit q B))

/-- The actual bounded circuit equals the canonical exact integer evaluation under the source budget. -/
theorem eval_circuit_packedSignedBits {p n : ℕ+} (N : Layers p n)
    (f q r W B : ℕ) (u : Fin (n : ℕ) → ℤ)
    (hf : f ≤ (p : ℕ)) (hq : q ≤ r) (hW : N.maxWidth ≤ W)
    (hu : ∀ i, |u i| ≤ (2 : ℤ) ^ r)
    (hbudget : r + N.depth * ((p : ℕ) + Nat.clog 2 (W + 1)) + 2 ≤ B) :
    (N.circuit f q B).eval (packedSignedBits B u) = signedBits B (N.integerEval f q u) := by
  induction N generalizing q r with
  | output A =>
      rw [circuit, eval_compose, Layer.eval_circuit_packedSignedBits]
      change inputWord (packedSignedBits B (A.integerEval q u)) 0 = _
      exact inputWord_packedSignedBits _ _
  | @hidden n width A tail ih =>
      have hn : (n : ℕ) ≤ W :=
        (Layers.hidden width A tail).inputWidth_le_maxWidth.trans hW
      have ht : tail.maxWidth ≤ W := (tail_maxWidth_le width A tail).trans hW
      have hb : r + (p : ℕ) + Nat.clog 2 (W + 1) + 2 ≤ B := by
        simp only [depth, Nat.add_mul, Nat.one_mul] at hbudget
        omega
      have hB : 0 < B := by omega
      have hrep (i : Fin (width : ℕ)) := signed_bounds_of_abs_le_pow
        (A.integerEval q u i) (r + (p : ℕ) + Nat.clog 2 (W + 1)) B
        (A.integerEval_abs_le q r W u i hq hn hu) hb
      have hnext (i : Fin (width : ℕ)) :
          |max 0 (A.integerEval q u i)| ≤
            (2 : ℤ) ^ (r + (p : ℕ) + Nat.clog 2 (W + 1)) := by
        rw [abs_of_nonneg (le_max_left 0 _)]
        exact max_le (by positivity)
          ((le_abs_self _).trans (A.integerEval_abs_le q r W u i hq hn hu))
      have hqr : q + f ≤ r + (p : ℕ) + Nat.clog 2 (W + 1) := by omega
      have htail : r + (p : ℕ) + Nat.clog 2 (W + 1) +
          tail.depth * ((p : ℕ) + Nat.clog 2 (W + 1)) + 2 ≤ B := by
        simp only [depth, Nat.add_mul, Nat.one_mul] at hbudget
        omega
      rw [circuit, eval_compose, eval_compose, Layer.eval_circuit_packedSignedBits,
        eval_reluBatch _ _ hB _ (fun i => (hrep i).1) (fun i => (hrep i).2)]
      exact ih (q + f) (r + (p : ℕ) + Nat.clog 2 (W + 1))
        (fun i => max 0 (A.integerEval q u i)) hqr ht hnext htail

theorem circuit_gateCount_le {p n : ℕ+} (N : Layers p n) (f q B W : ℕ)
    (hB : 0 < B) (hW : N.maxWidth ≤ W) :
    (N.circuit f q B).gateCount ≤ 256 * N.depth * W ^ 2 * (p : ℕ) * B := by
  induction N generalizing q with
  | output A =>
      have hn : (_ : ℕ) ≤ W := (Layers.output A).inputWidth_le_maxWidth.trans hW
      have hWpos : 0 < W := (Layers.output A).one_le_maxWidth.trans hW
      have ha := A.circuit_gateCount_le_square q B W hB hn hWpos
      rw [circuit, compose_gateCount, project_gateCount, Nat.add_zero]
      simp only [depth, Nat.mul_one]
      nlinarith only [ha]
  | @hidden n width A tail ih =>
      have hn : (n : ℕ) ≤ W := (Layers.hidden width A tail).inputWidth_le_maxWidth.trans hW
      have hw : (width : ℕ) ≤ W := (hiddenWidth_le_maxWidth width A tail).trans hW
      have ht : tail.maxWidth ≤ W := (tail_maxWidth_le width A tail).trans hW
      have hWpos : 0 < W := (Layers.hidden width A tail).one_le_maxWidth.trans hW
      have ha := A.circuit_gateCount_le_square q B W hB hn hw
      have hr := reluBatch_gateCount_le_square p width W B hw hWpos hB
      have hh := ih (q + f) ht
      rw [circuit, compose_gateCount, compose_gateCount]
      simp only [depth]
      nlinarith only [ha, hr, hh]

end Layers

namespace Network
open BooleanCircuit

/-- Reindex the padded word as the canonical single-word block expected by the first layer. -/
@[expose] def gridInputPackedCircuit (Φ : Network) (m : ℕ) :
    BooleanCircuit m (((1 : ℕ+) : ℕ) * Φ.B m) :=
  (project (fun i : Fin (((1 : ℕ+) : ℕ) * Φ.B m) =>
    (⟨i.val, by simpa using i.isLt⟩ : Fin (Φ.B m)))).compose (Φ.gridInputCircuit m)

theorem gridInputPackedCircuit_gateCount (Φ : Network) (m : ℕ) :
    (Φ.gridInputPackedCircuit m).gateCount = 1 := by
  rw [gridInputPackedCircuit, compose_gateCount, project_gateCount, gridInputCircuit_gateCount]

theorem eval_gridInputPackedCircuit (Φ : Network) (m : ℕ) (input : Fin m → Bool) :
    (Φ.gridInputPackedCircuit m).eval input =
      packedSignedBits (Φ.B m) (fun _ : Fin ((1 : ℕ+) : ℕ) => (bitsValue input : ℤ)) := by
  rw [gridInputPackedCircuit, eval_compose, gridInputCircuit_eq_signedBits]
  funext k
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv :
    Fin ((1 : ℕ+) : ℕ) × Fin (Φ.B m) ≃ Fin (((1 : ℕ+) : ℕ) * Φ.B m)).surjective k
  have hi : i.val = 0 := by have := i.isLt; change i.val < 1 at this; omega
  simp only [eval_project, packedSignedBits, packWords, Equiv.symm_apply_apply]
  congr 1
  apply Fin.ext
  change j.val + Φ.B m * i.val = j.val
  rw [hi]
  omega

/-- The complete literal integer network evaluator before its final output bit slice. -/
@[expose] def numeratorCircuit (Φ : Network) (m : ℕ) : BooleanCircuit m (Φ.B m) :=
  (Φ.layers.circuit Φ.f.val m (Φ.B m)).compose (Φ.gridInputPackedCircuit m)

theorem eval_numeratorCircuit (Φ : Network) (m : ℕ) (input : Fin m → Bool) :
    (Φ.numeratorCircuit m).eval input =
      signedBits (Φ.B m) (Φ.layers.integerEval Φ.f.val m
        (fun _ : Fin ((1 : ℕ+) : ℕ) => (bitsValue input : ℤ))) := by
  rw [numeratorCircuit, eval_compose, eval_gridInputPackedCircuit]
  have hf : Φ.f.val ≤ (Φ.p : ℕ) := Nat.le_of_lt_succ Φ.f.isLt
  have hu : ∀ _i : Fin ((1 : ℕ+) : ℕ), |(bitsValue input : ℤ)| ≤ (2 : ℤ) ^ m := by
    intro _i
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (bitsValue_lt_two_pow input).le
  exact Φ.layers.eval_circuit_packedSignedBits Φ.f.val m m Φ.maxWidth (Φ.B m)
    (fun _ => (bitsValue input : ℤ)) hf le_rfl le_rfl hu (by unfold B depth; omega)

theorem eval_numeratorCircuit_encode (Φ : Network) (m : ℕ) (j : Fin (2 ^ m)) :
    (Φ.numeratorCircuit m).eval ((bitsEquivFin m).symm j) =
      signedBits (Φ.B m) (Φ.gridNumerator m j) := by
  rw [eval_numeratorCircuit, bitsValue_bitsEquivFin_symm]
  rfl

theorem signedValue_numeratorCircuit (Φ : Network) (m : ℕ) (j : Fin (2 ^ m)) :
    signedValue ((Φ.numeratorCircuit m).eval ((bitsEquivFin m).symm j)) = Φ.gridNumerator m j := by
  rw [eval_numeratorCircuit_encode]
  exact Φ.signedValue_gridNumerator m j

theorem numeratorCircuit_gateCount_le (Φ : Network) (m : ℕ) :
    (Φ.numeratorCircuit m).gateCount ≤ 257 * Φ.S m := by
  have hB : 0 < Φ.B m := by have := Φ.input_width_le_B m; omega
  have h := Φ.layers.circuit_gateCount_le Φ.f.val m (Φ.B m) Φ.maxWidth hB le_rfl
  have hs : 0 < Φ.S m := by
    unfold S
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Φ.depth_pos
      (Nat.pow_pos Φ.one_le_maxWidth)) Φ.p.pos) hB
  rw [numeratorCircuit, compose_gateCount, gridInputPackedCircuit_gateCount]
  change (Φ.layers.circuit Φ.f.val m (Φ.B m)).gateCount ≤
    256 * Φ.depth * Φ.maxWidth ^ 2 * (Φ.p : ℕ) * Φ.B m at h
  unfold S at hs ⊢
  nlinarith only [h, hs]

end Network

end Autoformalization.ReLUQuadrature
