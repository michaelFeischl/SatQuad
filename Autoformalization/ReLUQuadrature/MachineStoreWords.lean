module

public import Autoformalization.ReLUQuadrature.MachineLoops

import Init.Omega

/-! An actual counted RAM-store loop, preserving the header registers and exposing a nonhalting exit. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Controls are remaining count4, destination pointer5, current word6, and one7. -/
def storeWordsPrefix : Program :=
  [.branchZero 4 6, .readNatInput 6, .store 5 6, .add 5 5 7, .sub 4 4 7, .jump 0]

/-- Standalone execution appends a halt to the composable prefix. -/
def storeWordsProgram : Program := storeWordsPrefix ++ [.halt]

/-- Write successive values at successive addresses, leaving every other cell unchanged. -/
def storeWordsMemory (memory : ℕ → ℕ) (base : ℕ) : List ℕ → (ℕ → ℕ)
  | [] => memory
  | x :: xs => storeWordsMemory (fun a => if a = base then x else memory a) (base + 1) xs

theorem storeWordsMemory_outside (memory : ℕ → ℕ) (base : ℕ) (xs : List ℕ) (a : ℕ)
    (ha : a < base ∨ base + xs.length ≤ a) : storeWordsMemory memory base xs a = memory a := by
  induction xs generalizing memory base with
  | nil => rfl
  | cons x xs ih =>
    rw [storeWordsMemory, ih _ (base + 1) (by simp only [List.length_cons] at ha; omega)]
    have hne : a ≠ base := by simp only [List.length_cons] at ha; omega
    simp only [hne, ↓reduceIte]

theorem storeWordsMemory_get (memory : ℕ → ℕ) (base : ℕ) (xs : List ℕ) (i : Fin xs.length) :
    storeWordsMemory memory base xs (base + i.val) = xs[i.val] := by
  induction xs generalizing memory base with
  | nil => exact i.elim0
  | cons x xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change storeWordsMemory (fun a => if a = base then x else memory a) (base + 1) xs (base + 0) = x
      change storeWordsMemory (fun a => if a = base then x else memory a) (base + 1) xs base = x
      simpa using storeWordsMemory_outside (fun a => if a = base then x else memory a)
        (base + 1) xs base (Or.inl (Nat.lt_succ_self base))
    · change storeWordsMemory (fun a => if a = base then x else memory a) (base + 1) xs
        (base + (j.val + 1)) = xs[j.val]
      have h := ih (fun a => if a = base then x else memory a) (base + 1) j
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- All non-control registers and all stream/buffer fields come from the supplied frame. -/
def storeWordsState (frame : MachineState) (remaining pointer carry : ℕ) (input : List Bool) : MachineState :=
  { frame with
    pc := 0
    memory := fun a => if a = 4 then remaining else if a = 5 then pointer else
      if a = 6 then carry else if a = 7 then 1 else frame.memory a
    input := input
    halted := false }

/-- Cost of the actual six-instruction body on each stored word; excludes exit and halt. -/
def storeWordsBodyCost (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => 73 + 2 * wordLength (xs.length + 1) + 2 * wordLength base +
      2 * x.bits.length + 2 * wordLength x + storeWordsBodyCost (base + 1) xs

/-- Exact loop-head state after all stores, before taking the final zero branch. -/
def storeWordsIterResult (frame : MachineState) (base : ℕ) (xs : List ℕ)
    (carry : ℕ) (rest : List Bool) : MachineState :=
  storeWordsState { frame with
      memory := storeWordsMemory frame.memory base xs
      elapsed := frame.elapsed + storeWordsBodyCost base xs }
    0 (base + xs.length) (xs.foldl (fun _ x => x) carry) rest

/-- One real store iteration, with no alias between the data destination and control registers. -/
theorem machineSteps_storeWords_cons (tail : Program) (oracle : Oracle) (frame : MachineState)
    (base : ℕ) (hb : 8 ≤ base) (x : ℕ) (xs : List ℕ) (carry : ℕ) (rest : List Bool) :
    machineSteps (storeWordsPrefix ++ tail) oracle 6
      (storeWordsState frame (xs.length + 1) base carry (encodeNat x ++ (xs.flatMap encodeNat ++ rest))) =
      some (storeWordsState
        { frame with
          memory := fun a => if a = base then x else frame.memory a
          elapsed := frame.elapsed + (73 + 2 * wordLength (xs.length + 1) + 2 * wordLength base +
            2 * x.bits.length + 2 * wordLength x) }
        xs.length (base + 1) x (xs.flatMap encodeNat ++ rest)) := by
  have h4 : (4 : ℕ) ≠ base := by omega
  have h5 : (5 : ℕ) ≠ base := by omega
  have h6 : (6 : ℕ) ≠ base := by omega
  have h7 : (7 : ℕ) ≠ base := by omega
  simp [machineSteps, machineStep, storeWordsPrefix, storeWordsState, MachineState.write,
    instructionCost, Instruction.immediates, machineReadCost, wordLength, h4, h5, h7]
  constructor
  · funext a
    by_cases ha4 : a = 4
    · simp [ha4]
    by_cases ha5 : a = 5
    · simp [ha5]
    by_cases ha6 : a = 6
    · simp [ha6, h6]
    by_cases ha7 : a = 7
    · simp [ha7, h7]
    simp [ha4, ha5, ha6, ha7]
  · omega

/-- Execute all real store iterations, leaving a running loop head with count zero. -/
theorem machineSteps_storeWords_iterations (tail : Program) (oracle : Oracle) (frame : MachineState)
    (base : ℕ) (hb : 8 ≤ base) (xs : List ℕ) (carry : ℕ) (rest : List Bool) :
    machineSteps (storeWordsPrefix ++ tail) oracle (6 * xs.length)
      (storeWordsState frame xs.length base carry (xs.flatMap encodeNat ++ rest)) =
      some (storeWordsIterResult frame base xs carry rest) := by
  induction xs generalizing frame base carry with
  | nil => simp [machineSteps, storeWordsIterResult, storeWordsMemory, storeWordsBodyCost]
  | cons x xs ih =>
    have hfuel : 6 * (x :: xs).length = 6 + 6 * xs.length := by
      simp only [List.length_cons]; omega
    rw [hfuel, machineSteps_add]
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc]
    rw [machineSteps_storeWords_cons tail oracle frame base hb, Option.bind_some,
      ih _ (base + 1) (by omega)]
    simp only [storeWordsIterResult, storeWordsMemory, storeWordsBodyCost,
      List.length_cons, List.foldl_cons, Nat.add_assoc, Nat.add_comm 1 xs.length]

/-- The zero branch exits at instruction 6 without halting or touching any buffer. -/
def storeWordsExitResult (frame : MachineState) (base : ℕ) (xs : List ℕ)
    (carry : ℕ) (rest : List Bool) : MachineState :=
  { storeWordsIterResult frame base xs carry rest with
    pc := 6
    elapsed := frame.elapsed + storeWordsBodyCost base xs + 11 }

theorem machineSteps_storeWords_exit (tail : Program) (oracle : Oracle) (frame : MachineState)
    (base : ℕ) (hb : 8 ≤ base) (xs : List ℕ) (carry : ℕ) (rest : List Bool) :
    machineSteps (storeWordsPrefix ++ tail) oracle (6 * xs.length + 1)
      (storeWordsState frame xs.length base carry (xs.flatMap encodeNat ++ rest)) =
      some (storeWordsExitResult frame base xs carry rest) := by
  rw [machineSteps_add, machineSteps_storeWords_iterations tail oracle frame base hb, Option.bind_some]
  simp [machineSteps, machineStep, storeWordsPrefix, storeWordsExitResult,
    storeWordsIterResult, storeWordsState, instructionCost, Instruction.immediates, wordLength]

/-- The standalone program adds its final halt and its actual existing-output charge. -/
def storeWordsResult (frame : MachineState) (base : ℕ) (xs : List ℕ)
    (carry : ℕ) (rest : List Bool) : MachineState :=
  { storeWordsExitResult frame base xs carry rest with
    pc := 7
    elapsed := frame.elapsed + storeWordsBodyCost base xs + 18 + frame.outputRev.length
    halted := true }

theorem machineSteps_storeWords (oracle : Oracle) (frame : MachineState)
    (base : ℕ) (hb : 8 ≤ base) (xs : List ℕ) (carry : ℕ) (rest : List Bool) :
    machineSteps storeWordsProgram oracle (6 * xs.length + 2)
      (storeWordsState frame xs.length base carry (xs.flatMap encodeNat ++ rest)) =
      some (storeWordsResult frame base xs carry rest) := by
  unfold storeWordsProgram
  rw [show 6 * xs.length + 2 = (6 * xs.length + 1) + 1 by omega,
    machineSteps_add, machineSteps_storeWords_exit [.halt] oracle frame base hb, Option.bind_some]
  simp [machineSteps, machineStep, storeWordsPrefix, storeWordsResult, storeWordsExitResult,
    storeWordsIterResult, storeWordsState, instructionCost, Instruction.immediates, wordLength]
  omega

theorem machineRunFrom_storeWords (oracle : Oracle) (frame : MachineState)
    (base : ℕ) (hb : 8 ≤ base) (xs : List ℕ) (carry : ℕ) (rest : List Bool) :
    machineRunFrom storeWordsProgram oracle (6 * xs.length + 2)
      (storeWordsState frame xs.length base carry (xs.flatMap encodeNat ++ rest)) =
      some (storeWordsResult frame base xs carry rest) :=
  machineRunFrom_of_steps storeWordsProgram oracle _ _ _
    (machineSteps_storeWords oracle frame base hb xs carry rest) rfl

/-- Each data address contains exactly the corresponding input word. -/
theorem storeWordsExitResult_get (frame : MachineState) (base : ℕ) (hb : 8 ≤ base)
    (xs : List ℕ) (carry : ℕ) (rest : List Bool) (i : Fin xs.length) :
    (storeWordsExitResult frame base xs carry rest).memory (base + i.val) = xs[i.val] := by
  have h4 : base + i.val ≠ 4 := by omega
  have h5 : base + i.val ≠ 5 := by omega
  have h6 : base + i.val ≠ 6 := by omega
  have h7 : base + i.val ≠ 7 := by omega
  simp only [storeWordsExitResult, storeWordsIterResult, storeWordsState, h4, h5, h6, h7,
    ↓reduceIte, storeWordsMemory_get]

/-- Arbitrary original memory outside both the control cells and the written interval is preserved. -/
theorem storeWordsExitResult_outside (frame : MachineState) (base : ℕ)
    (xs : List ℕ) (carry : ℕ) (rest : List Bool) (a : ℕ)
    (h4 : a ≠ 4) (h5 : a ≠ 5) (h6 : a ≠ 6) (h7 : a ≠ 7)
    (ha : a < base ∨ base + xs.length ≤ a) :
    (storeWordsExitResult frame base xs carry rest).memory a = frame.memory a := by
  simp only [storeWordsExitResult, storeWordsIterResult, storeWordsState, h4, h5, h6, h7,
    ↓reduceIte, storeWordsMemory_outside frame.memory base xs a ha]

/-- In particular all four header registers survive the store loop unchanged. -/
theorem storeWordsExitResult_header (frame : MachineState) (base : ℕ) (hb : 8 ≤ base)
    (xs : List ℕ) (carry : ℕ) (rest : List Bool) (a : Fin 4) :
    (storeWordsExitResult frame base xs carry rest).memory a = frame.memory a :=
  storeWordsExitResult_outside frame base xs carry rest a
    (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))

/-- The exit is composable: still running, with every untouched stream and history preserved. -/
theorem storeWordsExitResult_observations (frame : MachineState) (base : ℕ)
    (xs : List ℕ) (carry : ℕ) (rest : List Bool) :
    (storeWordsExitResult frame base xs carry rest).pc = 6 ∧
    (storeWordsExitResult frame base xs carry rest).halted = false ∧
    (storeWordsExitResult frame base xs carry rest).input = rest ∧
    (storeWordsExitResult frame base xs carry rest).answer = frame.answer ∧
    (storeWordsExitResult frame base xs carry rest).outputRev = frame.outputRev ∧
    (storeWordsExitResult frame base xs carry rest).queryRev = frame.queryRev ∧
    (storeWordsExitResult frame base xs carry rest).queriesRev = frame.queriesRev ∧
    (storeWordsExitResult frame base xs carry rest).memory 4 = 0 ∧
    (storeWordsExitResult frame base xs carry rest).memory 5 = base + xs.length ∧
    (storeWordsExitResult frame base xs carry rest).memory 7 = 1 ∧
    (storeWordsExitResult frame base xs carry rest).elapsed =
      frame.elapsed + storeWordsBodyCost base xs + 11 := by
  simp [storeWordsExitResult, storeWordsIterResult, storeWordsState]

/-- The real read/store value cost is bounded by twice its canonical code length. -/
theorem storeWords_value_cost_le (x : ℕ) :
    2 * x.bits.length + 2 * wordLength x ≤ 2 * (encodeNat x).length := by
  rw [encodeNat_length]
  have := wordLength_le_bits_length_add_one x
  omega

/-- Each pointer and counter word is charged on every iteration; data words use their actual lengths. -/
theorem storeWordsBodyCost_le_of_end_le (base : ℕ) (xs : List ℕ) (N : ℕ)
    (h : base + xs.length ≤ N) :
    storeWordsBodyCost base xs ≤ 2 * (xs.flatMap encodeNat).length +
      (73 + 4 * wordLength N) * xs.length := by
  induction xs generalizing base with
  | nil => simp [storeWordsBodyCost]
  | cons x xs ih =>
    have ht := ih (base + 1) (by simp only [List.length_cons] at h; omega)
    have hc := wordLength_mono (show xs.length + 1 ≤ N by
      simp only [List.length_cons] at h; omega)
    have hp := wordLength_mono (show base ≤ N by omega)
    have hv := storeWords_value_cost_le x
    simp only [storeWordsBodyCost, List.flatMap_cons, List.length_append, List.length_cons,
      Nat.mul_add, Nat.mul_one]
    omega

/-- Actual nonhalting elapsed time, with no repeated halt charge during block composition. -/
theorem storeWordsExitResult_elapsed_le (frame : MachineState) (base : ℕ)
    (xs : List ℕ) (carry : ℕ) (rest : List Bool) :
    (storeWordsExitResult frame base xs carry rest).elapsed ≤
      frame.elapsed + 2 * (xs.flatMap encodeNat).length +
        (73 + 4 * wordLength (base + xs.length)) * xs.length + 11 := by
  have := storeWordsBodyCost_le_of_end_le base xs (base + xs.length) le_rfl
  change frame.elapsed + storeWordsBodyCost base xs + 11 ≤ _
  omega

/-- Actual standalone elapsed time includes the pre-existing output buffer's halt cost. -/
theorem storeWordsResult_elapsed_le (frame : MachineState) (base : ℕ)
    (xs : List ℕ) (carry : ℕ) (rest : List Bool) :
    (storeWordsResult frame base xs carry rest).elapsed ≤
      frame.elapsed + 2 * (xs.flatMap encodeNat).length +
        (73 + 4 * wordLength (base + xs.length)) * xs.length + 18 + frame.outputRev.length := by
  have := storeWordsBodyCost_le_of_end_le base xs (base + xs.length) le_rfl
  change frame.elapsed + storeWordsBodyCost base xs + 18 + frame.outputRev.length ≤ _
  omega

end Autoformalization.ReLUQuadrature
