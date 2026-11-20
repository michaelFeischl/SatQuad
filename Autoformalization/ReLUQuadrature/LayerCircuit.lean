module

public import Autoformalization.ReLUQuadrature.CircuitBatch
public import Autoformalization.ReLUQuadrature.SignedMultiplier
public import Autoformalization.ReLUQuadrature.WordRepresentation
import Mathlib.Tactic.Ring

/-! Actual affine-layer circuits on word-major, MSB-first signed words. -/

public section
namespace Autoformalization.ReLUQuadrature

/-- Flatten a family of words in the canonical word-major order. -/
@[expose] def packWords {n B : ℕ} (words : Fin n → Fin B → Bool) : Fin (n * B) → Bool :=
  fun i => words (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- Encode each integer modulo the common word width and retain the source bit order. -/
@[expose] def packedSignedBits (B : ℕ) {n : ℕ} (values : Fin n → ℤ) : Fin (n * B) → Bool :=
  packWords (fun i => signedBits B (values i))

namespace BooleanCircuit

theorem inputWord_packWords {n B : ℕ} (words : Fin n → Fin B → Bool) (i : Fin n) :
    inputWord (packWords words) i = words i := by
  funext j
  simp only [inputWord, packWords, wordWire, Equiv.symm_apply_apply]

theorem inputWord_packedSignedBits {n B : ℕ} (values : Fin n → ℤ) (i : Fin n) :
    inputWord (packedSignedBits B values) i = signedBits B (values i) := inputWord_packWords _ _

/-- Sum represented integer residues without any signed-range premise. -/
theorem wordToBitVec_sumWords_of_words (n B : ℕ) (input : Fin (n * B) → Bool)
    (values : Fin n → ℤ)
    (hwords : ∀ i, wordToBitVec (inputWord input i) = BitVec.ofInt B (values i)) :
    wordToBitVec ((sumWords n B).eval input) = BitVec.ofInt B (∑ i, values i) := by
  cases B with
  | zero => exact Subsingleton.elim _ _
  | succ B =>
      induction n with
      | zero =>
          apply BitVec.eq_of_toNat_eq
          rw [wordToBitVec_toNat, sumWords_value]
          simp only [Fin.sum_univ_zero, Nat.zero_mod, BitVec.toNat_ofInt, Int.zero_emod, Int.toNat_zero]
      | succ n ih =>
          rw [eval_sumWords_succ, wordToBitVec_addWords, hwords 0]
          have ht : ∀ i : Fin n,
              wordToBitVec (inputWord (fun j => input (tailWordWiring n (B + 1) j)) i) =
                BitVec.ofInt (B + 1) (values i.succ) := by
            intro i
            rw [inputWord_tail]
            exact hwords i.succ
          rw [ih (values := fun i : Fin n => values i.succ)
            (input := fun j => input (tailWordWiring n (B + 1) j)) ht,
            Fin.sum_univ_succ, BitVec.ofInt_add]

end BooleanCircuit

namespace Layer
open BooleanCircuit

/-- The shifted bias followed by every weighted input word of one neuron. -/
@[expose] def neuronTerms {p n m : ℕ+} (A : Layer p n m) (q B : ℕ) (i : Fin (m : ℕ)) :
    Fin ((n : ℕ) + 1) → BooleanCircuit ((n : ℕ) * B) B :=
  Fin.cases (constBits ((n : ℕ) * B) B (signedBits B ((A.bias i).val * (2 : ℤ) ^ q)))
    (fun j => (signedMultiplier B (A.weight i j).val).compose (project (wordWire j)))

/-- Batch the actual affine terms and add them with the literal word-sum circuit. -/
@[expose] def neuronCircuit {p n m : ℕ+} (A : Layer p n m) (q B : ℕ) (i : Fin (m : ℕ)) :
    BooleanCircuit ((n : ℕ) * B) B :=
  (sumWords ((n : ℕ) + 1) B).compose (batch ((n : ℕ) * B) B ((n : ℕ) + 1) (A.neuronTerms q B i))

/-- Compute every affine output word from the same actual primary input block. -/
@[expose] def circuit {p n m : ℕ+} (A : Layer p n m) (q B : ℕ) :
    BooleanCircuit ((n : ℕ) * B) ((m : ℕ) * B) :=
  batch ((n : ℕ) * B) B m (A.neuronCircuit q B)

theorem wordToBitVec_neuronTerms {p n m : ℕ+} (A : Layer p n m) (q B : ℕ)
    (i : Fin (m : ℕ)) (u : Fin (n : ℕ) → ℤ) (j : Fin ((n : ℕ) + 1)) :
    wordToBitVec ((A.neuronTerms q B i j).eval (packedSignedBits B u)) =
      BitVec.ofInt B (Fin.cases ((A.bias i).val * (2 : ℤ) ^ q)
        (fun j => (A.weight i j).val * u j) j) := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [neuronTerms, Fin.cases_zero, eval_constBits, wordToBitVec_signedBits]
  · simp only [neuronTerms, Fin.cases_succ, eval_compose]
    change wordToBitVec ((signedMultiplier B (A.weight i j).val).eval
      (inputWord (packedSignedBits B u) j)) = _
    rw [inputWord_packedSignedBits, wordToBitVec_signedMultiplier,
      wordToBitVec_signedBits, ← BitVec.ofInt_mul]

/-- Universal modular affine evaluation, including arbitrary integer inputs and width zero. -/
theorem wordToBitVec_neuronCircuit {p n m : ℕ+} (A : Layer p n m) (q B : ℕ)
    (i : Fin (m : ℕ)) (u : Fin (n : ℕ) → ℤ) :
    wordToBitVec ((A.neuronCircuit q B i).eval (packedSignedBits B u)) =
      BitVec.ofInt B (A.integerEval q u i) := by
  rw [neuronCircuit, eval_compose]
  have h := wordToBitVec_sumWords_of_words ((n : ℕ) + 1) B
    ((batch ((n : ℕ) * B) B ((n : ℕ) + 1) (A.neuronTerms q B i)).eval (packedSignedBits B u))
    (Fin.cases ((A.bias i).val * (2 : ℤ) ^ q) (fun j => (A.weight i j).val * u j))
    (by intro j; rw [eval_batch_word]; exact A.wordToBitVec_neuronTerms q B i u j)
  simpa only [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, integerEval] using h

theorem wordToBitVec_circuit_word {p n m : ℕ+} (A : Layer p n m) (q B : ℕ)
    (u : Fin (n : ℕ) → ℤ) (i : Fin (m : ℕ)) :
    wordToBitVec (inputWord ((A.circuit q B).eval (packedSignedBits B u)) i) =
      BitVec.ofInt B (A.integerEval q u i) := by
  rw [circuit, eval_batch_word]
  exact A.wordToBitVec_neuronCircuit q B i u

/-- The complete literal layer output is the canonical packed encoding of its integer outputs. -/
theorem eval_circuit_packedSignedBits {p n m : ℕ+} (A : Layer p n m) (q B : ℕ)
    (u : Fin (n : ℕ) → ℤ) :
    (A.circuit q B).eval (packedSignedBits B u) = packedSignedBits B (A.integerEval q u) := by
  funext k
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv : (Fin (m : ℕ) × Fin B) ≃ Fin ((m : ℕ) * B)).surjective k
  have hword : inputWord ((A.circuit q B).eval (packedSignedBits B u)) i =
      inputWord (packedSignedBits B (A.integerEval q u)) i := by
    apply wordToBitVec_injective
    rw [wordToBitVec_circuit_word, inputWord_packedSignedBits, wordToBitVec_signedBits]
  exact congrFun hword j

/-- Exact signed output is a consequence of the computed integer's representability. -/
theorem signedValue_circuit_word {p n m : ℕ+} (A : Layer p n m) (q B : ℕ)
    (hB : 0 < B) (u : Fin (n : ℕ) → ℤ) (i : Fin (m : ℕ))
    (hlo : -(2 : ℤ) ^ (B - 1) ≤ A.integerEval q u i)
    (hhi : A.integerEval q u i < (2 : ℤ) ^ (B - 1)) :
    signedValue (inputWord ((A.circuit q B).eval (packedSignedBits B u)) i) = A.integerEval q u i := by
  rw [signedValue, wordToBitVec_circuit_word]
  exact BitVec.toInt_ofInt_eq_self hB hlo hhi

theorem neuronTerms_gateCount_sum_le {p n m : ℕ+} (A : Layer p n m) (q B : ℕ)
    (hB : 0 < B) (i : Fin (m : ℕ)) :
    (∑ j, (A.neuronTerms q B i j).gateCount) ≤ 2 + (n : ℕ) * (55 * (B * (p : ℕ))) := by
  rw [Fin.sum_univ_succ]
  simp only [neuronTerms, Fin.cases_zero, Fin.cases_succ, constBits_gateCount,
    compose_gateCount, project_gateCount, Nat.zero_add]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _j : Fin (n : ℕ), 55 * (B * (p : ℕ)) :=
      Finset.sum_le_sum fun j _ => signedMultiplier_coefficient_gateCount_linear (A.weight i j) B hB
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

/-- An absolute gate bound for the actual circuit of one affine neuron. -/
theorem neuronCircuit_gateCount_le {p n m : ℕ+} (A : Layer p n m) (q B : ℕ)
    (hB : 0 < B) (i : Fin (m : ℕ)) :
    (A.neuronCircuit q B i).gateCount ≤ 100 * ((n : ℕ) * (p : ℕ) * B) := by
  have hnB : (n : ℕ) * B ≤ (n : ℕ) * (p : ℕ) * B :=
    Nat.mul_le_mul_right B (Nat.le_mul_of_pos_right n p.pos)
  have hBN : B ≤ (n : ℕ) * (p : ℕ) * B :=
    (Nat.le_mul_of_pos_left B n.pos).trans hnB
  have hprod : 1 ≤ (n : ℕ) * (p : ℕ) * B := Nat.mul_pos (Nat.mul_pos n.pos p.pos) hB
  rw [neuronCircuit, compose_gateCount, batch_gateCount]
  calc
    _ ≤ (2 + (n : ℕ) * (55 * (B * (p : ℕ)))) + (17 * ((n : ℕ) + 1) * B + 1) :=
      Nat.add_le_add (A.neuronTerms_gateCount_sum_le q B hB i) (sumWords_gateCount_le _ _)
    _ = 55 * ((n : ℕ) * (p : ℕ) * B) + 17 * ((n : ℕ) * B) + 17 * B + 3 := by ring
    _ ≤ _ := by omega

/-- Batching actual neuron circuits gives the source's dense affine-layer order. -/
theorem circuit_gateCount_le {p n m : ℕ+} (A : Layer p n m) (q B : ℕ) (hB : 0 < B) :
    (A.circuit q B).gateCount ≤ 100 * ((n : ℕ) * (m : ℕ) * (p : ℕ) * B) := by
  rw [circuit, batch_gateCount]
  calc
    _ ≤ ∑ _i : Fin (m : ℕ), 100 * ((n : ℕ) * (p : ℕ) * B) :=
      Finset.sum_le_sum fun i _ => A.neuronCircuit_gateCount_le q B hB i
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      ring

end Layer
end Autoformalization.ReLUQuadrature
