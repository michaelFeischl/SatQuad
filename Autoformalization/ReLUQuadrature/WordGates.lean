module

public import Autoformalization.ReLUQuadrature.ParallelCircuit
public import Autoformalization.ReLUQuadrature.BitWordLemmas
public import Autoformalization.ReLUQuadrature.SignedWords

/-! Literal parallel gates and signed ReLU masking of MSB-first words. -/

public section

namespace Autoformalization.ReLUQuadrature

namespace BooleanCircuit

/-- Evaluate a finite family of literal gates sharing the same primary inputs. -/
@[expose] def parallelGates {m : ℕ} : (n : ℕ) → (Fin n → Gate m) → BooleanCircuit m n
  | 0, _ => project Fin.elim0
  | n + 1, gates =>
      (parallelGates n (fun i => gates i.castSucc)).parallel (ofGate (gates (Fin.last n)))

theorem parallelGates_gateCount {m n : ℕ} (gates : Fin n → Gate m) :
    (parallelGates n gates).gateCount = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [parallelGates, parallel_gateCount, ofGate_gateCount, ih]

theorem eval_parallelGates {m n : ℕ} (gates : Fin n → Gate m)
    (input : Fin m → Bool) (i : Fin n) :
    (parallelGates n gates).eval input i = (gates i).eval input := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change ((parallelGates n (fun j => gates j.castSucc)).parallel
          (ofGate (gates (Fin.last n)))).eval input ((0 : Fin 1).natAdd n) = _
        rw [eval_parallel_right, eval_ofGate]
      · change ((parallelGates n (fun j => gates j.castSucc)).parallel
          (ofGate (gates (Fin.last n)))).eval input (j.castAdd 1) = _
        rw [eval_parallel_left, ih]

/-- Add one complemented sign wire while retaining every primary bit as an output. -/
@[expose] def signStage (k : ℕ) : BooleanCircuit (k + 1) (k + 2) where
  wires := k + 2
  chain := GateChain.inputs.append (.not 0)
  outputs := id

theorem signStage_gateCount (k : ℕ) : (signStage k).gateCount = 1 := rfl

theorem eval_signStage_input (k : ℕ) (input : Fin (k + 1) → Bool) (i : Fin (k + 1)) :
    (signStage k).eval input i.castSucc = input i :=
  GateChain.eval_append_castSucc .inputs (.not 0) input i

theorem eval_signStage_sign (k : ℕ) (input : Fin (k + 1) → Bool) :
    (signStage k).eval input (Fin.last (k + 1)) = !input 0 :=
  GateChain.eval_append_last .inputs (.not 0) input

/-- Signed ReLU: retain every bit exactly when the most-significant sign bit is false. -/
@[expose] def reluMask : (B : ℕ) → BooleanCircuit B B
  | 0 => project id
  | k + 1 =>
      (parallelGates (k + 1) (fun i => Gate.and i.castSucc (Fin.last (k + 1)))).compose
        (signStage k)

theorem reluMask_gateCount (B : ℕ) : (reluMask B).gateCount ≤ B + 1 := by
  cases B with
  | zero => decide
  | succ k =>
      rw [reluMask, compose_gateCount, parallelGates_gateCount, signStage_gateCount]
      omega

theorem eval_reluMask_succ (k : ℕ) (input : Fin (k + 1) → Bool) :
    (reluMask (k + 1)).eval input = fun i => if input 0 then false else input i := by
  funext i
  rw [reluMask, eval_compose, eval_parallelGates]
  change ((signStage k).eval input i.castSucc &&
    (signStage k).eval input (Fin.last (k + 1))) = _
  rw [eval_signStage_input, eval_signStage_sign]
  cases input 0 <;> simp

/-- Complement each input bit using exactly one NOT gate per bit. -/
@[expose] def bitwiseNot (B : ℕ) : BooleanCircuit B B :=
  parallelGates B Gate.not

theorem bitwiseNot_gateCount (B : ℕ) : (bitwiseNot B).gateCount = B :=
  parallelGates_gateCount _

theorem eval_bitwiseNot (B : ℕ) (input : Fin B → Bool) (i : Fin B) :
    (bitwiseNot B).eval input i = !input i := eval_parallelGates _ _ _

/-- Pairwise AND of two consecutive words, with no duplicated primary inputs. -/
@[expose] def bitwiseAnd (B : ℕ) : BooleanCircuit (B + B) B :=
  parallelGates B (fun i => Gate.and (i.castAdd B) (i.natAdd B))

theorem bitwiseAnd_gateCount (B : ℕ) : (bitwiseAnd B).gateCount = B :=
  parallelGates_gateCount _

theorem eval_bitwiseAnd (B : ℕ) (input : Fin (B + B) → Bool) (i : Fin B) :
    (bitwiseAnd B).eval input i = (input (i.castAdd B) && input (i.natAdd B)) :=
  eval_parallelGates _ _ _

end BooleanCircuit

theorem signedValue_false (B : ℕ) : signedValue (fun _ : Fin B => false) = 0 := by
  simp [signedValue, BitVec.toInt_eq_toNat_cond, wordToBitVec_toNat, bitsValue]

theorem signedValue_nonneg_of_head_false {k : ℕ} (input : Fin (k + 1) → Bool)
    (h : input 0 = false) : 0 ≤ signedValue input := by
  have ht := bitsValue_lt_two_pow (fun i : Fin k => input i.succ)
  have hv : bitsValue input = bitsValue (fun i : Fin k => input i.succ) := by
    rw [bitsValue_succ, h]
    simp
  have hlt : 2 * bitsValue input < 2 ^ (k + 1) := by
    rw [hv, pow_succ]
    omega
  rw [signedValue, BitVec.toInt_eq_toNat_cond, wordToBitVec_toNat, ite_eq_left hlt]
  exact Int.natCast_nonneg _

theorem signedValue_neg_of_head_true {k : ℕ} (input : Fin (k + 1) → Bool)
    (h : input 0 = true) : signedValue input < 0 := by
  have hv : bitsValue input = 2 ^ k + bitsValue (fun i : Fin k => input i.succ) := by
    rw [bitsValue_succ, h]
    simp
  have hnot : ¬2 * bitsValue input < 2 ^ (k + 1) := by
    rw [hv, pow_succ]
    omega
  rw [signedValue, BitVec.toInt_eq_toNat_cond, wordToBitVec_toNat, ite_eq_right hnot]
  apply sub_neg.mpr
  exact_mod_cast bitsValue_lt_two_pow input

/-- Actual signed two's-complement ReLU, with no sign or range premise. -/
theorem BooleanCircuit.signedValue_reluMask (B : ℕ) (input : Fin B → Bool) :
    signedValue ((reluMask B).eval input) = max 0 (signedValue input) := by
  cases B with
  | zero =>
      have he : input = (fun _ : Fin 0 => false) := by funext i; exact Fin.elim0 i
      subst input
      change signedValue (fun _ : Fin 0 => false) = _
      rw [signedValue_false]
      simp
  | succ k =>
      rw [eval_reluMask_succ]
      cases h : input 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (max_eq_right (signedValue_nonneg_of_head_false input h)).symm
      · simp only [↓reduceIte]
        rw [signedValue_false]
        exact (max_eq_left (le_of_lt (signedValue_neg_of_head_true input h))).symm

end Autoformalization.ReLUQuadrature
