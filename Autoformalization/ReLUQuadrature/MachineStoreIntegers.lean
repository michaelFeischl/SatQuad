module

public import Autoformalization.ReLUQuadrature.MachineStoreWords
public import Autoformalization.ReLUQuadrature.MachineReadSigned
public import Autoformalization.ReLUQuadrature.NetworkRecords

import Init.Omega

/-! Actual signed-parameter input to contiguous sign/magnitude RAM pairs. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Two ordinary RAM words represent each signed source integer, in source order. -/
def integerWords (xs : List ℤ) : List ℕ :=
  xs.flatMap signedParameterWords

theorem integerWords_length (xs : List ℤ) : (integerWords xs).length = 2 * xs.length :=
  signedParameterWords_list_length xs

/-- Controls4/5 hold count/pointer;6/7 hold sign/magnitude;8 holds one. -/
def storeIntegersPrefix : Program :=
  [.branchZero 4 9, .readInput 6 9, .readNatInput 7, .store 5 6,
    .add 5 5 8, .store 5 7, .add 5 5 8, .sub 4 4 8, .jump 0]

def storeIntegersState (frame : MachineState) (remaining pointer sign magnitude : ℕ)
    (input : List Bool) : MachineState :=
  { frame with
    pc := 0
    memory := fun a => if a = 4 then remaining else if a = 5 then pointer else
      if a = 6 then sign else if a = 7 then magnitude else if a = 8 then 1 else frame.memory a
    input := input
    halted := false }

/-- Cost charged by the actual nine instructions, with no halt cost. -/
def storeIntegersBodyCost (base : ℕ) : List ℤ → ℕ
  | [] => 0
  | z :: zs => 127 + 2 * wordLength (zs.length + 1) + 2 * wordLength base +
      2 * wordLength (base + 1) + 2 * z.natAbs.bits.length + 2 * wordLength z.natAbs +
      storeIntegersBodyCost (base + 2) zs

def storeIntegersIterResult (frame : MachineState) (base : ℕ) (xs : List ℤ)
    (sign magnitude : ℕ) (rest : List Bool) : MachineState :=
  storeIntegersState { frame with
      memory := storeWordsMemory frame.memory base (integerWords xs)
      elapsed := frame.elapsed + storeIntegersBodyCost base xs }
    0 (base + 2 * xs.length) (xs.foldl (fun _ z => if z < 0 then 1 else 0) sign)
    (xs.foldl (fun _ z => z.natAbs) magnitude) rest

/-- Exact intermediate state after branch and the two source reads. -/
def storeIntegersReadResult (frame : MachineState) (remaining base : ℕ) (z : ℤ)
    (rest : List Bool) : MachineState :=
  { storeIntegersState frame remaining base (if z < 0 then 1 else 0) z.natAbs rest with
    pc := 3
    elapsed := frame.elapsed + (32 + wordLength remaining + 2 * z.natAbs.bits.length + wordLength z.natAbs) }

theorem machineSteps_storeIntegers_read (tail : Program) (oracle : Oracle) (frame : MachineState)
    (remaining base sign magnitude : ℕ) (z : ℤ) (rest : List Bool) :
    machineSteps (storeIntegersPrefix ++ tail) oracle 3
      (storeIntegersState frame (remaining + 1) base sign magnitude (encodeInt z ++ rest)) =
      some (storeIntegersReadResult frame (remaining + 1) base z rest) := by
  simp [machineSteps, machineStep, storeIntegersPrefix, storeIntegersState, MachineState.write,
    encodeInt, instructionCost, Instruction.immediates, machineReadCost, wordLength,
    storeIntegersReadResult]
  constructor
  · funext a
    by_cases h4 : a = 4
    · simp [h4]
    by_cases h5 : a = 5
    · simp [h5]
    by_cases h6 : a = 6
    · simp [h6]
    by_cases h7 : a = 7
    · simp [h7]
    simp [h4, h5, h6, h7]
  · omega

/-- Exact state after storing both words, with the pointer still at the second cell. -/
def storeIntegersPairResult (frame : MachineState) (remaining base : ℕ) (z : ℤ)
    (rest : List Bool) : MachineState :=
  { storeIntegersState
      { frame with memory := fun a => if a = base + 1 then z.natAbs else
        if a = base then (if z < 0 then 1 else 0) else frame.memory a }
      remaining (base + 1) (if z < 0 then 1 else 0) z.natAbs rest with
    pc := 6
    elapsed := frame.elapsed + (77 + wordLength remaining + 2 * wordLength base +
      wordLength (base + 1) + 2 * z.natAbs.bits.length + 2 * wordLength z.natAbs) }

theorem machineSteps_storeIntegers_pair (tail : Program) (oracle : Oracle) (frame : MachineState)
    (remaining base : ℕ) (hb : 16 ≤ base) (z : ℤ) (rest : List Bool) :
    machineSteps (storeIntegersPrefix ++ tail) oracle 3
      (storeIntegersReadResult frame remaining base z rest) =
      some (storeIntegersPairResult frame remaining base z rest) := by
  have h5 : (5 : ℕ) ≠ base := by omega
  have h7 : (7 : ℕ) ≠ base := by omega
  have h8 : (8 : ℕ) ≠ base := by omega
  by_cases hz : z < 0 <;>
    simp [machineSteps, machineStep, storeIntegersPrefix, storeIntegersState, MachineState.write,
      instructionCost, Instruction.immediates, wordLength, storeIntegersReadResult,
      storeIntegersPairResult, h5, h7, h8, hz]
  all_goals constructor
  all_goals try omega
  all_goals
    funext a
    by_cases ha4 : a = 4
    · simp [ha4, show (4 : ℕ) ≠ base by omega, show (4 : ℕ) ≠ base + 1 by omega]
    by_cases ha5 : a = 5
    · simp [ha5, show (5 : ℕ) ≠ base + 1 by omega]
    by_cases ha6 : a = 6
    · simp [ha6, show (6 : ℕ) ≠ base by omega, show (6 : ℕ) ≠ base + 1 by omega]
    by_cases ha7 : a = 7
    · simp [ha7, h7, show (7 : ℕ) ≠ base + 1 by omega]
    by_cases ha8 : a = 8
    · simp [ha8, h8, show (8 : ℕ) ≠ base + 1 by omega]
    simp [ha4, ha5, ha6, ha7, ha8]

/-- The last three instructions advance the pointer, decrement the count, and return to the loop head. -/
theorem machineSteps_storeIntegers_advance (tail : Program) (oracle : Oracle) (frame : MachineState)
    (remaining base : ℕ) (z : ℤ) (rest : List Bool) :
    machineSteps (storeIntegersPrefix ++ tail) oracle 3
      (storeIntegersPairResult frame (remaining + 1) base z rest) =
      some (storeIntegersState
        { frame with
          memory := fun a => if a = base + 1 then z.natAbs else
            if a = base then (if z < 0 then 1 else 0) else frame.memory a
          elapsed := frame.elapsed + (127 + 2 * wordLength (remaining + 1) +
            2 * wordLength base + 2 * wordLength (base + 1) +
            2 * z.natAbs.bits.length + 2 * wordLength z.natAbs) }
        remaining (base + 2) (if z < 0 then 1 else 0) z.natAbs rest) := by
  simp [machineSteps, machineStep, storeIntegersPrefix, storeIntegersState, MachineState.write,
    instructionCost, Instruction.immediates, wordLength, storeIntegersPairResult]
  constructor
  · funext a
    by_cases h4 : a = 4
    · simp [h4]
    by_cases h5 : a = 5
    · simp [h5]
    simp [h4, h5]
  · omega

/-- One real full iteration, assembled from three checked three-step executions. -/
theorem machineSteps_storeIntegers_cons (tail : Program) (oracle : Oracle) (frame : MachineState)
    (base : ℕ) (hb : 16 ≤ base) (z : ℤ) (zs : List ℤ) (sign magnitude : ℕ) (rest : List Bool) :
    machineSteps (storeIntegersPrefix ++ tail) oracle 9
      (storeIntegersState frame (zs.length + 1) base sign magnitude
        (encodeInt z ++ (zs.flatMap encodeInt ++ rest))) =
      some (storeIntegersState
        { frame with
          memory := fun a => if a = base + 1 then z.natAbs else
            if a = base then (if z < 0 then 1 else 0) else frame.memory a
          elapsed := frame.elapsed + (127 + 2 * wordLength (zs.length + 1) +
            2 * wordLength base + 2 * wordLength (base + 1) +
            2 * z.natAbs.bits.length + 2 * wordLength z.natAbs) }
        zs.length (base + 2) (if z < 0 then 1 else 0) z.natAbs (zs.flatMap encodeInt ++ rest)) := by
  rw [show (9 : ℕ) = 3 + (3 + 3) from rfl, machineSteps_add,
    machineSteps_storeIntegers_read, Option.bind_some, machineSteps_add,
    machineSteps_storeIntegers_pair tail oracle frame _ base hb, Option.bind_some,
    machineSteps_storeIntegers_advance]

theorem integerWords_cons (z : ℤ) (zs : List ℤ) :
    integerWords (z :: zs) = (if z < 0 then 1 else 0) :: z.natAbs :: integerWords zs := by
  by_cases hz : z < 0 <;> simp [integerWords, signedParameterWords, hz]

theorem machineSteps_storeIntegers_iterations (tail : Program) (oracle : Oracle) (frame : MachineState)
    (base : ℕ) (hb : 16 ≤ base) (xs : List ℤ) (sign magnitude : ℕ) (rest : List Bool) :
    machineSteps (storeIntegersPrefix ++ tail) oracle (9 * xs.length)
      (storeIntegersState frame xs.length base sign magnitude (xs.flatMap encodeInt ++ rest)) =
      some (storeIntegersIterResult frame base xs sign magnitude rest) := by
  induction xs generalizing frame base sign magnitude with
  | nil => simp [machineSteps, storeIntegersIterResult, storeWordsMemory,
      integerWords, storeIntegersBodyCost]
  | cons z xs ih =>
    rw [show 9 * (z :: xs).length = 9 + 9 * xs.length by simp only [List.length_cons]; omega,
      machineSteps_add]
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc]
    rw [machineSteps_storeIntegers_cons tail oracle frame base hb, Option.bind_some,
      ih _ (base + 2) (by omega)]
    simp only [storeIntegersIterResult, integerWords_cons, storeWordsMemory, storeIntegersBodyCost,
      List.length_cons, List.foldl_cons, Nat.mul_add, Nat.mul_one, Nat.add_assoc,
      Nat.add_comm 2 (2 * xs.length)]

/-- Exact nonhalting exit, ready to enter the arbitrary instruction tail. -/
def storeIntegersExitResult (frame : MachineState) (base : ℕ) (xs : List ℤ)
    (sign magnitude : ℕ) (rest : List Bool) : MachineState :=
  { storeIntegersIterResult frame base xs sign magnitude rest with
    pc := 9
    elapsed := frame.elapsed + storeIntegersBodyCost base xs + 12 }

theorem machineSteps_storeIntegers_exit (tail : Program) (oracle : Oracle) (frame : MachineState)
    (base : ℕ) (hb : 16 ≤ base) (xs : List ℤ) (sign magnitude : ℕ) (rest : List Bool) :
    machineSteps (storeIntegersPrefix ++ tail) oracle (9 * xs.length + 1)
      (storeIntegersState frame xs.length base sign magnitude (xs.flatMap encodeInt ++ rest)) =
      some (storeIntegersExitResult frame base xs sign magnitude rest) := by
  rw [machineSteps_add, machineSteps_storeIntegers_iterations tail oracle frame base hb, Option.bind_some]
  simp [machineSteps, machineStep, storeIntegersPrefix, storeIntegersExitResult,
    storeIntegersIterResult, storeIntegersState, instructionCost, Instruction.immediates, wordLength]

/-- Every RAM word is the corresponding entry of the canonical signed-pair record. -/
theorem storeIntegersExitResult_get (frame : MachineState) (base : ℕ) (hb : 16 ≤ base)
    (xs : List ℤ) (sign magnitude : ℕ) (rest : List Bool) (i : Fin (integerWords xs).length) :
    (storeIntegersExitResult frame base xs sign magnitude rest).memory (base + i.val) =
      (integerWords xs)[i.val] := by
  have h4 : base + i.val ≠ 4 := by omega
  have h5 : base + i.val ≠ 5 := by omega
  have h6 : base + i.val ≠ 6 := by omega
  have h7 : base + i.val ≠ 7 := by omega
  have h8 : base + i.val ≠ 8 := by omega
  simp only [storeIntegersExitResult, storeIntegersIterResult, storeIntegersState,
    h4, h5, h6, h7, h8, ↓reduceIte, storeWordsMemory_get]

/-- All non-control memory outside the written interval is preserved. -/
theorem storeIntegersExitResult_outside (frame : MachineState) (base : ℕ)
    (xs : List ℤ) (sign magnitude : ℕ) (rest : List Bool) (a : ℕ)
    (hc : a < 4 ∨ 8 < a) (ha : a < base ∨ base + 2 * xs.length ≤ a) :
    (storeIntegersExitResult frame base xs sign magnitude rest).memory a = frame.memory a := by
  have h4 : a ≠ 4 := by omega
  have h5 : a ≠ 5 := by omega
  have h6 : a ≠ 6 := by omega
  have h7 : a ≠ 7 := by omega
  have h8 : a ≠ 8 := by omega
  have hout : a < base ∨ base + (integerWords xs).length ≤ a := by
    rwa [integerWords_length]
  simp only [storeIntegersExitResult, storeIntegersIterResult, storeIntegersState,
    h4, h5, h6, h7, h8, ↓reduceIte,
    storeWordsMemory_outside frame.memory base (integerWords xs) a hout]

theorem storeIntegersExitResult_header (frame : MachineState) (base : ℕ) (hb : 16 ≤ base)
    (xs : List ℤ) (sign magnitude : ℕ) (rest : List Bool) (a : Fin 4) :
    (storeIntegersExitResult frame base xs sign magnitude rest).memory a = frame.memory a :=
  storeIntegersExitResult_outside frame base xs sign magnitude rest a
    (Or.inl a.isLt) (Or.inl (by omega))

theorem storeIntegersExitResult_observations (frame : MachineState) (base : ℕ)
    (xs : List ℤ) (sign magnitude : ℕ) (rest : List Bool) :
    (storeIntegersExitResult frame base xs sign magnitude rest).pc = 9 ∧
    (storeIntegersExitResult frame base xs sign magnitude rest).halted = false ∧
    (storeIntegersExitResult frame base xs sign magnitude rest).input = rest ∧
    (storeIntegersExitResult frame base xs sign magnitude rest).answer = frame.answer ∧
    (storeIntegersExitResult frame base xs sign magnitude rest).outputRev = frame.outputRev ∧
    (storeIntegersExitResult frame base xs sign magnitude rest).queryRev = frame.queryRev ∧
    (storeIntegersExitResult frame base xs sign magnitude rest).queriesRev = frame.queriesRev ∧
    (storeIntegersExitResult frame base xs sign magnitude rest).memory 4 = 0 ∧
    (storeIntegersExitResult frame base xs sign magnitude rest).memory 5 = base + 2 * xs.length ∧
    (storeIntegersExitResult frame base xs sign magnitude rest).memory 8 = 1 ∧
    (storeIntegersExitResult frame base xs sign magnitude rest).elapsed =
      frame.elapsed + storeIntegersBodyCost base xs + 12 := by
  simp [storeIntegersExitResult, storeIntegersIterResult, storeIntegersState]

theorem storeIntegers_value_cost_le (z : ℤ) :
    2 * z.natAbs.bits.length + 2 * wordLength z.natAbs ≤ 2 * (encodeInt z).length := by
  have hv := storeWords_value_cost_le z.natAbs
  simp only [encodeInt, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Honest bit cost: actual encoded values plus repeated counter and pointer costs. -/
theorem storeIntegersBodyCost_le_of_end_le (base : ℕ) (xs : List ℤ) (N : ℕ)
    (h : base + 2 * xs.length ≤ N) :
    storeIntegersBodyCost base xs ≤ 2 * (xs.flatMap encodeInt).length +
      (127 + 6 * wordLength N) * xs.length := by
  induction xs generalizing base with
  | nil => simp [storeIntegersBodyCost]
  | cons z xs ih =>
    have ht := ih (base + 2) (by simp only [List.length_cons] at h; omega)
    have hc := wordLength_mono (show xs.length + 1 ≤ N by
      simp only [List.length_cons] at h; omega)
    have hp := wordLength_mono (show base ≤ N by omega)
    have hp' := wordLength_mono (show base + 1 ≤ N by
      simp only [List.length_cons] at h; omega)
    have hv := storeIntegers_value_cost_le z
    simp only [storeIntegersBodyCost, List.flatMap_cons, List.length_append, List.length_cons,
      Nat.mul_add, Nat.mul_one]
    omega

theorem storeIntegersExitResult_elapsed_le (frame : MachineState) (base : ℕ)
    (xs : List ℤ) (sign magnitude : ℕ) (rest : List Bool) :
    (storeIntegersExitResult frame base xs sign magnitude rest).elapsed ≤
      frame.elapsed + 2 * (xs.flatMap encodeInt).length +
        (127 + 6 * wordLength (base + 2 * xs.length)) * xs.length + 12 := by
  have := storeIntegersBodyCost_le_of_end_le base xs (base + 2 * xs.length) le_rfl
  change frame.elapsed + storeIntegersBodyCost base xs + 12 ≤ _
  omega

end Autoformalization.ReLUQuadrature
