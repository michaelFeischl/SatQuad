module

public import Autoformalization.ReLUQuadrature.NetworkParserProgram
public import Autoformalization.ReLUQuadrature.MachineLoops

import Init.Omega

/-! Actual depth/maximum-width update and layer continuation in the fixed parser. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Explicit running entry to the finishing block, with all other state supplied by the frame. -/
def networkParserFinishInput (frame : MachineState) (hidden : Bool) (width depth previous : ℕ) : MachineState :=
  { frame with
    pc := 39
    memory := fun a => if a = 8 then 1 else if a = 10 then hidden.toNat else
      if a = 12 then width else if a = 13 then depth else if a = 14 then previous else frame.memory a
    halted := false }

/-- The copy and the back jump are executed only on their respective branches. -/
def networkParserFinishSteps (hidden : Bool) (width previous : ℕ) : ℕ :=
  4 + (if previous < width then 1 else 0) + (if hidden then 1 else 0)

/-- Exact cost of the actual instruction addresses39 through44. -/
def networkParserFinishCost (hidden : Bool) (width depth previous : ℕ) : ℕ :=
  102 + wordLength depth + wordLength width + wordLength previous + wordLength (width - previous) +
    (if previous < width then 22 + wordLength width else 0) + (if hidden then 17 else 0)

def networkParserFinishOutput (frame : MachineState) (hidden : Bool) (width depth previous : ℕ) : MachineState :=
  { networkParserFinishInput frame hidden width depth previous with
    pc := if hidden then 4 else 45
    memory := fun a => if a = 15 then width - previous else if a = 14 then max previous width else
      if a = 13 then depth + 1 else (networkParserFinishInput frame hidden width depth previous).memory a
    elapsed := frame.elapsed + networkParserFinishCost hidden width depth previous }

private theorem finish_fetch_39 (tail : Program) :
    (networkParserPrefix ++ tail)[39]? = some (.add 13 13 8) := rfl

private theorem finish_fetch_40 (tail : Program) :
    (networkParserPrefix ++ tail)[40]? = some (.sub 15 12 14) := rfl

private theorem finish_fetch_41 (tail : Program) :
    (networkParserPrefix ++ tail)[41]? = some (.branchZero 15 43) := rfl

private theorem finish_fetch_42 (tail : Program) :
    (networkParserPrefix ++ tail)[42]? = some (.copy 14 12) := rfl

private theorem finish_fetch_43 (tail : Program) :
    (networkParserPrefix ++ tail)[43]? = some (.branchZero 10 45) := rfl

private theorem finish_fetch_44 (tail : Program) :
    (networkParserPrefix ++ tail)[44]? = some (.jump 4) := rfl

/-- State after the depth addition and width-difference subtraction. -/
def networkParserFinishCalc (frame : MachineState) (hidden : Bool) (width depth previous : ℕ) : MachineState :=
  { networkParserFinishInput frame hidden width depth previous with
    pc := 41
    memory := fun a => if a = 15 then width - previous else if a = 13 then depth + 1 else
      (networkParserFinishInput frame hidden width depth previous).memory a
    elapsed := frame.elapsed + 53 + wordLength depth + wordLength width + wordLength previous }

/-- State after the optional maximum-width copy, before the final layer-tag branch. -/
def networkParserFinishMax (frame : MachineState) (hidden : Bool) (width depth previous : ℕ) : MachineState :=
  { networkParserFinishOutput frame hidden width depth previous with
    pc := 43
    elapsed := frame.elapsed + 77 + wordLength depth + wordLength width + wordLength previous +
      wordLength (width - previous) + (if previous < width then 22 + wordLength width else 0) }

theorem machineSteps_networkParser_finish_calc (tail : Program) (oracle : Oracle) (frame : MachineState)
    (hidden : Bool) (width depth previous : ℕ) :
    machineSteps (networkParserPrefix ++ tail) oracle 2
      (networkParserFinishInput frame hidden width depth previous) =
      some (networkParserFinishCalc frame hidden width depth previous) := by
  simp [machineSteps, machineStep, finish_fetch_39, finish_fetch_40, networkParserFinishInput,
    networkParserFinishCalc, MachineState.write, instructionCost, Instruction.immediates, wordLength]
  omega

theorem machineSteps_networkParser_finish_max (tail : Program) (oracle : Oracle) (frame : MachineState)
    (hidden : Bool) (width depth previous : ℕ) :
    machineSteps (networkParserPrefix ++ tail) oracle (1 + if previous < width then 1 else 0)
      (networkParserFinishCalc frame hidden width depth previous) =
      some (networkParserFinishMax frame hidden width depth previous) := by
  by_cases h : previous < width
  · have hn : width - previous ≠ 0 := by omega
    have hm : max previous width = width := max_eq_right (Nat.le_of_lt h)
    simp [machineSteps, machineStep, finish_fetch_41, finish_fetch_42, networkParserFinishInput,
      networkParserFinishCalc, networkParserFinishMax, networkParserFinishOutput,
      MachineState.write, instructionCost, Instruction.immediates, wordLength, h, hn, hm]
    constructor
    · funext a
      by_cases h14 : a = 14
      · simp [h14]
      by_cases h15 : a = 15
      · simp [h15]
      simp [h14, h15]
    · omega
  · have hz : width - previous = 0 := by omega
    have hm : max previous width = previous := max_eq_left (by omega)
    simp [machineSteps, machineStep, finish_fetch_41, networkParserFinishInput,
      networkParserFinishCalc, networkParserFinishMax, networkParserFinishOutput,
      MachineState.write, instructionCost, Instruction.immediates, wordLength, h, hz, hm]
    constructor
    · funext a
      by_cases h14 : a = 14
      · simp [h14]
      simp [h14]
    · omega

theorem machineSteps_networkParser_finish_branch (tail : Program) (oracle : Oracle) (frame : MachineState)
    (hidden : Bool) (width depth previous : ℕ) :
    machineSteps (networkParserPrefix ++ tail) oracle (1 + if hidden then 1 else 0)
      (networkParserFinishMax frame hidden width depth previous) =
      some (networkParserFinishOutput frame hidden width depth previous) := by
  cases hidden
  · simp [machineSteps, machineStep, finish_fetch_43, networkParserFinishInput,
      networkParserFinishMax, networkParserFinishOutput, networkParserFinishCost,
      instructionCost, Instruction.immediates, wordLength]
    omega
  · simp [machineSteps, machineStep, finish_fetch_43, finish_fetch_44, networkParserFinishInput,
      networkParserFinishMax, networkParserFinishOutput, networkParserFinishCost,
      instructionCost, Instruction.immediates, wordLength]
    omega

/-- Execute all actual finishing instructions, without any layer-parsing hypothesis. -/
theorem machineSteps_networkParser_finish (tail : Program) (oracle : Oracle) (frame : MachineState)
    (hidden : Bool) (width depth previous : ℕ) :
    machineSteps (networkParserPrefix ++ tail) oracle (networkParserFinishSteps hidden width previous)
      (networkParserFinishInput frame hidden width depth previous) =
      some (networkParserFinishOutput frame hidden width depth previous) := by
  have hs : networkParserFinishSteps hidden width previous =
      2 + ((1 + if previous < width then 1 else 0) + (1 + if hidden then 1 else 0)) := by
    unfold networkParserFinishSteps
    omega
  rw [hs, machineSteps_add, machineSteps_networkParser_finish_calc, Option.bind_some,
    machineSteps_add, machineSteps_networkParser_finish_max, Option.bind_some,
    machineSteps_networkParser_finish_branch]

/-- The entire tail uses between four and six actual instructions. -/
theorem networkParserFinishSteps_bounds (hidden : Bool) (width previous : ℕ) :
    4 ≤ networkParserFinishSteps hidden width previous ∧
      networkParserFinishSteps hidden width previous ≤ 6 := by
  unfold networkParserFinishSteps
  split_ifs <;> decide

/-- A common natural cap bounds every operand word charged by this fixed tail. -/
theorem networkParserFinishCost_le (hidden : Bool) (width depth previous N : ℕ)
    (hw : width ≤ N) (hd : depth ≤ N) (hp : previous ≤ N) :
    networkParserFinishCost hidden width depth previous ≤ 146 * wordLength N := by
  have hww := wordLength_mono hw
  have hdw := wordLength_mono hd
  have hpw := wordLength_mono hp
  have hdiff := wordLength_mono ((Nat.sub_le width previous).trans hw)
  have hpos : 1 ≤ wordLength N := by unfold wordLength; omega
  unfold networkParserFinishCost
  split_ifs <;> omega

/-- All memory except the three actual destination registers is unchanged from entry. -/
theorem networkParserFinishOutput_memory (frame : MachineState) (hidden : Bool)
    (width depth previous a : ℕ) (h13 : a ≠ 13) (h14 : a ≠ 14) (h15 : a ≠ 15) :
    (networkParserFinishOutput frame hidden width depth previous).memory a =
      (networkParserFinishInput frame hidden width depth previous).memory a := by
  simp only [networkParserFinishOutput, h13, h14, h15, ↓reduceIte]

/-- Exact updated architectural counters, with all streams and oracle history preserved. -/
theorem networkParserFinishOutput_observations (frame : MachineState) (hidden : Bool)
    (width depth previous : ℕ) :
    (networkParserFinishOutput frame hidden width depth previous).pc = (if hidden then 4 else 45) ∧
    (networkParserFinishOutput frame hidden width depth previous).halted = false ∧
    (networkParserFinishOutput frame hidden width depth previous).memory 13 = depth + 1 ∧
    (networkParserFinishOutput frame hidden width depth previous).memory 14 = max previous width ∧
    (networkParserFinishOutput frame hidden width depth previous).memory 15 = width - previous ∧
    (networkParserFinishOutput frame hidden width depth previous).input = frame.input ∧
    (networkParserFinishOutput frame hidden width depth previous).answer = frame.answer ∧
    (networkParserFinishOutput frame hidden width depth previous).outputRev = frame.outputRev ∧
    (networkParserFinishOutput frame hidden width depth previous).queryRev = frame.queryRev ∧
    (networkParserFinishOutput frame hidden width depth previous).queriesRev = frame.queriesRev ∧
    (networkParserFinishOutput frame hidden width depth previous).elapsed =
      frame.elapsed + networkParserFinishCost hidden width depth previous := by
  simp [networkParserFinishOutput, networkParserFinishInput]

end Autoformalization.ReLUQuadrature
