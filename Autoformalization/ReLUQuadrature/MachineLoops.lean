module

public import Autoformalization.ReLUQuadrature.MachineExecution

import Mathlib.Data.Nat.Size
import Init.Omega

/-! An actual counted loop copying canonical natural words from input to the query buffer. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Registers 0,1,2 hold the last word, remaining count, and one. No oracle call occurs. -/
def copyNaturalsProgram : Program :=
  [.branchZero 1 5, .readNatInput 0, .writeNatQuery 0, .sub 1 1 2, .jump 0, .halt]

/-- Explicit loop-entry frame. Query is in chronological order; the machine stores its reverse. -/
def copyNaturalsState (remaining carry : ℕ) (input query : List Bool) (elapsed : ℕ) : MachineState where
  pc := 0
  memory := fun a => if a = 0 then carry else if a = 1 then remaining else if a = 2 then 1 else 0
  input := input
  answer := []
  outputRev := []
  queryRev := query.reverse
  queriesRev := []
  elapsed := elapsed
  halted := false

/-- Exact sum of the real loop-body costs and the terminating branch/halt costs. -/
def copyNaturalsCost : List ℕ → ℕ
  | [] => 16
  | x :: xs => 42 + 2 * wordLength (xs.length + 1) + 4 * x.bits.length +
      2 * wordLength x + copyNaturalsCost xs

/-- Expected final state, including the actual last-read register and all emitted query bits. -/
def copyNaturalsResult (xs : List ℕ) (carry : ℕ) (rest query : List Bool) (elapsed : ℕ) : MachineState :=
  { copyNaturalsState 0 (xs.foldl (fun _ x => x) carry) rest (query ++ xs.flatMap encodeNat)
      (elapsed + copyNaturalsCost xs) with pc := 6, halted := true }

/-- One nonempty iteration performs five literal instructions. -/
theorem machineSteps_copyNaturals_cons (oracle : Oracle) (x : ℕ) (xs : List ℕ)
    (carry : ℕ) (rest query : List Bool) (elapsed : ℕ) :
    machineSteps copyNaturalsProgram oracle 5
      (copyNaturalsState (xs.length + 1) carry (encodeNat x ++ (xs.flatMap encodeNat ++ rest)) query elapsed) =
      some (copyNaturalsState xs.length x (xs.flatMap encodeNat ++ rest) (query ++ encodeNat x)
        (elapsed + (42 + 2 * wordLength (xs.length + 1) + 4 * x.bits.length + 2 * wordLength x))) := by
  simp [machineSteps, machineStep, copyNaturalsProgram, copyNaturalsState,
    MachineState.write, instructionCost, Instruction.immediates, machineReadCost,
    wordLength, List.reverse_append]
  constructor
  · funext a
    by_cases h0 : a = 0
    · simp [h0]
    by_cases h1 : a = 1
    · simp [h1]
    simp only [h0, h1, ↓reduceIte]
  · omega

/-- The zero-count branch and halt take exactly two instructions. -/
theorem machineSteps_copyNaturals_nil (oracle : Oracle) (carry : ℕ)
    (rest query : List Bool) (elapsed : ℕ) :
    machineSteps copyNaturalsProgram oracle 2 (copyNaturalsState 0 carry rest query elapsed) =
      some (copyNaturalsResult [] carry rest query elapsed) := by
  simp [machineSteps, machineStep, copyNaturalsProgram, copyNaturalsState,
    copyNaturalsResult, copyNaturalsCost, instructionCost, Instruction.immediates, wordLength]

/-- Complete exact execution of the counted loop, preserving every trailing input bit. -/
theorem machineSteps_copyNaturals (oracle : Oracle) (xs : List ℕ) (carry : ℕ)
    (rest query : List Bool) (elapsed : ℕ) :
    machineSteps copyNaturalsProgram oracle (5 * xs.length + 2)
      (copyNaturalsState xs.length carry (xs.flatMap encodeNat ++ rest) query elapsed) =
      some (copyNaturalsResult xs carry rest query elapsed) := by
  induction xs generalizing carry query elapsed with
  | nil => exact machineSteps_copyNaturals_nil oracle carry rest query elapsed
  | cons x xs ih =>
    have hfuel : 5 * (x :: xs).length + 2 = 5 + (5 * xs.length + 2) := by
      simp only [List.length_cons]
      omega
    rw [hfuel, machineSteps_add]
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc]
    rw [machineSteps_copyNaturals_cons, Option.bind_some, ih]
    simp only [copyNaturalsResult, copyNaturalsCost, List.foldl_cons, List.flatMap_cons,
      List.append_assoc, Nat.add_assoc]

/-- End-to-end bounded execution from the explicit counted-copy frame. -/
theorem machineRunFrom_copyNaturals (oracle : Oracle) (xs : List ℕ) (carry : ℕ)
    (rest query : List Bool) (elapsed : ℕ) :
    machineRunFrom copyNaturalsProgram oracle (5 * xs.length + 2)
      (copyNaturalsState xs.length carry (xs.flatMap encodeNat ++ rest) query elapsed) =
      some (copyNaturalsResult xs carry rest query elapsed) :=
  machineRunFrom_of_steps copyNaturalsProgram oracle _ _ _
    (machineSteps_copyNaturals oracle xs carry rest query elapsed) rfl

/-- All observable final data, including forward query order and absence of calls. -/
theorem copyNaturalsResult_observations (xs : List ℕ) (carry : ℕ)
    (rest query : List Bool) (elapsed : ℕ) :
    (copyNaturalsResult xs carry rest query elapsed).input = rest ∧
    (copyNaturalsResult xs carry rest query elapsed).queryRev.reverse = query ++ xs.flatMap encodeNat ∧
    (copyNaturalsResult xs carry rest query elapsed).queries = [] ∧
    (copyNaturalsResult xs carry rest query elapsed).elapsed = elapsed + copyNaturalsCost xs ∧
    (copyNaturalsResult xs carry rest query elapsed).halted = true := by
  simp only [copyNaturalsResult, copyNaturalsState, MachineState.queries, List.reverse_reverse,
    List.reverse_nil, and_self]

/-- Unsigned machine word length is monotone, with zero still occupying one bit. -/
theorem wordLength_mono {n N : ℕ} (h : n ≤ N) : wordLength n ≤ wordLength N := by
  unfold wordLength
  apply Nat.add_le_add_right
  by_cases hn : n = 0
  · simp only [hn, Nat.log2_zero, Nat.zero_le]
  · have hN : N ≠ 0 := by omega
    exact (Nat.le_log2 hN).mpr ((Nat.log2_self_le hn).trans h)

/-- The machine word differs from the canonical payload length only at zero. -/
theorem wordLength_le_bits_length_add_one (n : ℕ) : wordLength n ≤ n.bits.length + 1 := by
  by_cases hn : n = 0
  · simp only [hn, wordLength, Nat.log2_zero, Nat.zero_bits, List.length_nil, Nat.le_refl]
  · have hlog : n.log2 < n.bits.length := by
      rw [Nat.size_eq_bits_len]
      exact (Nat.log2_lt hn).mpr (Nat.lt_size_self n)
    unfold wordLength
    omega

/-- Reading and rewriting the value part is linear in its actual canonical encoding. -/
theorem copyNaturals_value_cost_le (n : ℕ) :
    4 * n.bits.length + 2 * wordLength n ≤ 3 * (encodeNat n).length := by
  rw [encodeNat_length]
  have := wordLength_le_bits_length_add_one n
  omega

/-- A global counter-width cap bounds all actual decrements and tests of the loop. -/
theorem copyNaturalsCost_le_of_length_le (xs : List ℕ) (N : ℕ) (h : xs.length ≤ N) :
    copyNaturalsCost xs ≤ 16 + 3 * (xs.flatMap encodeNat).length +
      (42 + 2 * wordLength N) * xs.length := by
  induction xs with
  | nil => simp only [copyNaturalsCost, List.flatMap_nil, List.length_nil, Nat.mul_zero,
      Nat.add_zero, Nat.le_refl]
  | cons x xs ih =>
    have htail := ih (show xs.length ≤ N by simp only [List.length_cons] at h; omega)
    have hcounter := wordLength_mono (show xs.length + 1 ≤ N by exact h)
    have hvalue := copyNaturals_value_cost_le x
    simp only [copyNaturalsCost, List.flatMap_cons, List.length_append, List.length_cons,
      Nat.mul_add, Nat.mul_one]
    omega

/-- Honest total bound: encoded data length plus repeated counter-word costs. -/
theorem copyNaturalsCost_le (xs : List ℕ) :
    copyNaturalsCost xs ≤ 16 + 3 * (xs.flatMap encodeNat).length +
      (42 + 2 * wordLength xs.length) * xs.length :=
  copyNaturalsCost_le_of_length_le xs xs.length le_rfl

/-- Actual successful semantics and bit-cost bound for the fixed copying loop. -/
theorem machineRunFrom_copyNaturals_spec (oracle : Oracle) (xs : List ℕ) (carry : ℕ)
    (rest query : List Bool) (elapsed : ℕ) :
    ∃ t : MachineState,
      machineRunFrom copyNaturalsProgram oracle (5 * xs.length + 2)
        (copyNaturalsState xs.length carry (xs.flatMap encodeNat ++ rest) query elapsed) = some t ∧
      t.halted = true ∧ t.input = rest ∧ t.queryRev.reverse = query ++ xs.flatMap encodeNat ∧
      t.queries = [] ∧ t.elapsed ≤ elapsed + 16 + 3 * (xs.flatMap encodeNat).length +
        (42 + 2 * wordLength xs.length) * xs.length := by
  have ho := copyNaturalsResult_observations xs carry rest query elapsed
  refine ⟨copyNaturalsResult xs carry rest query elapsed,
    machineRunFrom_copyNaturals oracle xs carry rest query elapsed,
    ho.2.2.2.2, ho.1, ho.2.1, ho.2.2.1, ?_⟩
  rw [ho.2.2.2.1]
  simpa only [Nat.add_assoc] using Nat.add_le_add_left (copyNaturalsCost_le xs) elapsed

end Autoformalization.ReLUQuadrature
