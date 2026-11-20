module

public import Autoformalization.ReLUQuadrature.MachineGateEmitterUnary

/-! Exact query/output buffer symmetry for real instruction runs without asymmetric operations. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Exchange the two write sinks; all other instruction data is unchanged. -/
def Instruction.swapBuffers : Instruction → Instruction
  | .writeOutput a => .writeQuery a
  | .writeQuery a => .writeOutput a
  | .writeNatOutput a => .writeNatQuery a
  | .writeNatQuery a => .writeNatOutput a
  | i => i

/-- The three excluded operations either inspect one buffer or have asymmetric flush cost. -/
def Instruction.bufferSymmetric : Instruction → Prop
  | .callOracle | .clearQuery | .halt => False
  | _ => True

def Program.bufferSymmetric (program : Program) : Prop :=
  ∀ i ∈ program, i.bufferSymmetric

def MachineState.swapBuffers (s : MachineState) : MachineState :=
  { s with outputRev := s.queryRev, queryRev := s.outputRev }

@[simp] theorem Instruction.swapBuffers_swapBuffers (i : Instruction) :
    i.swapBuffers.swapBuffers = i := by cases i <;> rfl

@[simp] theorem MachineState.swapBuffers_swapBuffers (s : MachineState) :
    s.swapBuffers.swapBuffers = s := rfl

@[simp] theorem Instruction.bufferSymmetric_swapBuffers (i : Instruction) :
    i.swapBuffers.bufferSymmetric = i.bufferSymmetric := by cases i <;> rfl

/-- Every component except the two buffers is preserved, in particular the exact elapsed cost. -/
theorem MachineState.swapBuffers_frame (s : MachineState) :
    s.swapBuffers.pc = s.pc ∧ s.swapBuffers.memory = s.memory ∧
    s.swapBuffers.input = s.input ∧ s.swapBuffers.answer = s.answer ∧
    s.swapBuffers.queriesRev = s.queriesRev ∧ s.swapBuffers.elapsed = s.elapsed ∧
    s.swapBuffers.halted = s.halted ∧ s.swapBuffers.outputRev = s.queryRev ∧
    s.swapBuffers.queryRev = s.outputRev := by simp [MachineState.swapBuffers]

theorem instructionCost_swapBuffers (oracle : Oracle) (i : Instruction) (s : MachineState)
    (hi : i.bufferSymmetric) :
    instructionCost oracle i.swapBuffers s.swapBuffers = instructionCost oracle i s := by
  cases i <;> simp_all [Instruction.bufferSymmetric, Instruction.swapBuffers,
    instructionCost, Instruction.immediates, MachineState.swapBuffers]

/-- This is an equality of the actual option-valued step, including every failure and EOF branch. -/
theorem machineStep_swapBuffers (program : Program) (oracle : Oracle) (s : MachineState)
    (hp : program.bufferSymmetric) :
    machineStep (program.map Instruction.swapBuffers) oracle s.swapBuffers =
      (machineStep program oracle s).map MachineState.swapBuffers := by
  cases hh : s.halted with
  | true => simp [machineStep, MachineState.swapBuffers, hh]
  | false =>
    cases hg : program[s.pc]? with
    | none => simp [machineStep, MachineState.swapBuffers, hh, hg, List.getElem?_map]
    | some i =>
      have hi := hp i (List.mem_of_getElem? hg)
      have hc := instructionCost_swapBuffers oracle i s hi
      have hhalt : s.swapBuffers.halted = s.halted := rfl
      have hpc : s.swapBuffers.pc = s.pc := rfl
      simp only [machineStep, hhalt, hpc, hh, Bool.false_eq_true, ite_false,
        List.getElem?_map, hg, Option.map_some, bind, Option.bind_some]
      rw [hc]
      cases i <;> simp only [Instruction.bufferSymmetric] at hi <;>
        simp only [Instruction.swapBuffers, MachineState.swapBuffers, MachineState.write,
          Option.map_some]
      all_goals first
        | rfl
        | (split <;> rfl)
        | (cases readMachineWord s.input <;> rfl)
        | (cases readMachineWord s.answer <;> rfl)

/-- Arbitrarily many real steps commute with exchanging the buffers, with no cost change. -/
theorem machineSteps_swapBuffers (program : Program) (oracle : Oracle) (n : ℕ)
    (s : MachineState) (hp : program.bufferSymmetric) :
    machineSteps (program.map Instruction.swapBuffers) oracle n s.swapBuffers =
      (machineSteps program oracle n s).map MachineState.swapBuffers := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [machineSteps, machineStep_swapBuffers program oracle s hp]
    cases hs : machineStep program oracle s with
    | none => rfl
    | some t => exact ih t

/-- The restriction is discharged by inspection of each concrete emitter prefix. -/
theorem andClauseInstructions_bufferSymmetric : andClauseInstructions.bufferSymmetric := by
  simp [Program.bufferSymmetric, andClauseInstructions, Instruction.bufferSymmetric]

theorem fixedClauseInstructions_bufferSymmetric : fixedClauseInstructions.bufferSymmetric := by
  simp [Program.bufferSymmetric, fixedClauseInstructions, Instruction.bufferSymmetric]

theorem notClauseInstructions_bufferSymmetric : notClauseInstructions.bufferSymmetric := by
  simp [Program.bufferSymmetric, notClauseInstructions, Instruction.bufferSymmetric]

@[simp] theorem andClauseInputState_swapBuffers (frame : MachineState) (z a b : ℕ) :
    (andClauseInputState frame z a b).swapBuffers =
      andClauseInputState frame.swapBuffers z a b := rfl

@[simp] theorem unaryClauseInputState_swapBuffers (frame : MachineState) (z a : ℕ) :
    (unaryClauseInputState frame z a).swapBuffers =
      unaryClauseInputState frame.swapBuffers z a := rfl

/-- The real AND prefix writes the same bytes to output, with the identical elapsed cost. -/
theorem machineSteps_andClauses_output (oracle : Oracle) (frame : MachineState) (z a b : ℕ) :
    machineSteps (andClauseInstructions.map Instruction.swapBuffers) oracle 26
      (andClauseInputState frame z a b) =
      some (andClauseOutputState frame.swapBuffers z a b).swapBuffers := by
  have h := machineSteps_swapBuffers andClauseInstructions oracle 26
    (andClauseInputState frame.swapBuffers z a b) andClauseInstructions_bufferSymmetric
  have he := machineSteps_andClauses [] oracle frame.swapBuffers z a b
  simp only [List.append_nil] at he
  rw [he] at h
  simpa only [andClauseInputState_swapBuffers, MachineState.swapBuffers_swapBuffers,
    Option.map_some] using h

theorem machineSteps_fixedClause_output (oracle : Oracle) (frame : MachineState)
    (z : ℕ) (value : Bool) :
    machineSteps (fixedClauseInstructions.map Instruction.swapBuffers) oracle 4
      (unaryClauseInputState frame z value.toNat) =
      some (fixedClauseOutputState frame.swapBuffers z value).swapBuffers := by
  have h := machineSteps_swapBuffers fixedClauseInstructions oracle 4
    (unaryClauseInputState frame.swapBuffers z value.toNat) fixedClauseInstructions_bufferSymmetric
  have he := machineSteps_fixedClause [] oracle frame.swapBuffers z value
  simp only [List.append_nil] at he
  rw [he] at h
  simpa only [unaryClauseInputState_swapBuffers, MachineState.swapBuffers_swapBuffers,
    Option.map_some] using h

theorem machineSteps_notClauses_output (oracle : Oracle) (frame : MachineState) (z a : ℕ) :
    machineSteps (notClauseInstructions.map Instruction.swapBuffers) oracle 14
      (unaryClauseInputState frame z a) =
      some (notClauseOutputState frame.swapBuffers z a).swapBuffers := by
  have h := machineSteps_swapBuffers notClauseInstructions oracle 14
    (unaryClauseInputState frame.swapBuffers z a) notClauseInstructions_bufferSymmetric
  have he := machineSteps_notClauses [] oracle frame.swapBuffers z a
  simp only [List.append_nil] at he
  rw [he] at h
  simpa only [unaryClauseInputState_swapBuffers, MachineState.swapBuffers_swapBuffers,
    Option.map_some] using h

/-- The transformed work state appends bytes to output and preserves the old query buffer. -/
theorem andClauseWorkState_swapBuffers_output (frame : MachineState)
    (z a b pc scratch cost : ℕ) (bytes : List Bool) :
    (andClauseWorkState frame.swapBuffers z a b pc scratch cost bytes).swapBuffers.outputBits =
      frame.outputBits ++ bytes ∧
    (andClauseWorkState frame.swapBuffers z a b pc scratch cost bytes).swapBuffers.queryRev =
      frame.queryRev ∧
    (andClauseWorkState frame.swapBuffers z a b pc scratch cost bytes).swapBuffers.elapsed =
      frame.elapsed + cost := by
  simp [andClauseWorkState, MachineState.swapBuffers, MachineState.outputBits]

end Autoformalization.ReLUQuadrature
