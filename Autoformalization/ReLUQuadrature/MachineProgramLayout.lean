module

public import Autoformalization.ReLUQuadrature.MachineExecution

import Init.Omega

/-! Literal relocation of instruction blocks, with exact one-step observable state preservation. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Shift control-flow addresses only; register addresses and literal values remain unchanged. -/
def Instruction.relocate (offset : ℕ) : Instruction → Instruction
  | .jump target => .jump (offset + target)
  | .branchZero src target => .branchZero src (offset + target)
  | .readInput dst eofTarget => .readInput dst (offset + eofTarget)
  | .readAnswer dst eofTarget => .readAnswer dst (offset + eofTarget)
  | instruction => instruction

/-- Relocate every instruction of a finite block. -/
def relocateProgram (offset : ℕ) (program : Program) : Program :=
  program.map (Instruction.relocate offset)

@[simp] theorem relocateProgram_length (offset : ℕ) (program : Program) :
    (relocateProgram offset program).length = program.length := by
  simp only [relocateProgram, List.length_map]

/-- Fetching inside a relocated block is independent of the surrounding instructions. -/
theorem relocateProgram_fetch (pre block suffix : Program) (offset i : ℕ)
    (hpre : pre.length = offset) (hi : i < block.length) :
    (pre ++ relocateProgram offset block ++ suffix)[offset + i]? =
      (block[i]?).map (Instruction.relocate offset) := by
  rw [List.append_assoc]
  rw [List.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa only [relocateProgram_length] using hi)]
  exact List.getElem?_map

/-- Change only the control-flow origin and the separately accounted elapsed time. -/
def MachineState.relocate (offset elapsed : ℕ) (s : MachineState) : MachineState :=
  { s with pc := offset + s.pc, elapsed := elapsed }

/-- One relocated step preserves all other state fields and charges its actual relocated cost.
The theorem does not equate local and relocated instruction costs. -/
theorem machineStep_relocate (pre block suffix : Program) (offset elapsed : ℕ)
    (hpre : pre.length = offset) (oracle : Oracle) (s : MachineState) (i : Instruction)
    (hfetch : block[s.pc]? = some i) :
    machineStep (pre ++ relocateProgram offset block ++ suffix) oracle
      (s.relocate offset elapsed) =
      (machineStep block oracle s).map (fun t =>
        t.relocate offset (elapsed + instructionCost oracle (i.relocate offset)
          (s.relocate offset elapsed))) := by
  have hi : s.pc < block.length := (List.getElem?_eq_some_iff.mp hfetch).choose
  have hfetch' := relocateProgram_fetch pre block suffix offset s.pc hpre hi
  rw [hfetch, Option.map_some, List.append_assoc] at hfetch'
  cases hhalt : s.halted
  · cases i <;>
      simp [machineStep, MachineState.relocate, hhalt, hfetch, hfetch',
        Instruction.relocate, MachineState.write, Nat.add_assoc]
    case branchZero src target => split <;> simp_all
    case readInput dst target => cases s.input <;> rfl
    case readAnswer dst target => cases s.answer <;> rfl
  · simp [machineStep, MachineState.relocate, hhalt]

end Autoformalization.ReLUQuadrature
