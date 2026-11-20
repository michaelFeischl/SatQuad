module

public import Autoformalization.ReLUQuadrature.MachineProgramLayout
public import Autoformalization.ReLUQuadrature.MachineLoops
public import Autoformalization.ReLUQuadrature.EncodingSize

import Mathlib.Tactic.Positivity

/-! Address-length overhead of literal relocation, charged by the frozen machine cost. -/

public section

namespace Autoformalization.ReLUQuadrature

theorem wordLength_add_le (a b : ℕ) : wordLength (a + b) ≤ wordLength a + wordLength b := by
  have ha : a < 2 ^ wordLength a := Nat.lt_log2_self
  have hb : b < 2 ^ wordLength b := Nat.lt_log2_self
  have hwa := wordLength_pos a
  have hwb := wordLength_pos b
  have hpa : 2 ≤ 2 ^ wordLength a := by
    exact (by decide : 2 ≤ 2^1).trans (Nat.pow_le_pow_right (by decide) hwa)
  have hpb : 2 ≤ 2 ^ wordLength b := by
    exact (by decide : 2 ≤ 2^1).trans (Nat.pow_le_pow_right (by decide) hwb)
  have hp : a + b < 2 ^ (wordLength a + wordLength b) := by
    rw [pow_add]
    nlinarith
  by_cases hz : a + b = 0
  · simp only [hz, wordLength, Nat.log2_zero]
    omega
  · have hl := (Nat.log2_lt hz).mpr hp
    change (a+b).log2 + 1 ≤ _
    omega

/-- Relocation changes at most three address words in each instruction's actual cost. -/
theorem instructionCost_relocate_le (oracle : Oracle) (i : Instruction)
    (s : MachineState) (offset elapsed : ℕ) :
    instructionCost oracle (i.relocate offset) (s.relocate offset elapsed) ≤
      instructionCost oracle i s + 3 * wordLength offset := by
  have hp := wordLength_add_le offset s.pc
  have hn : wordLength (offset + s.pc + 1) ≤ wordLength offset + wordLength (s.pc+1) := by
    simpa only [Nat.add_assoc] using wordLength_add_le offset (s.pc+1)
  cases i <;> simp only [Instruction.relocate, instructionCost, MachineState.relocate,
    Instruction.immediates, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> try omega
  case jump target => have ht := wordLength_add_le offset target; omega
  case branchZero src target => have ht := wordLength_add_le offset target; omega
  case readInput dst target => have ht := wordLength_add_le offset target; omega
  case readAnswer dst target => have ht := wordLength_add_le offset target; omega

end Autoformalization.ReLUQuadrature
