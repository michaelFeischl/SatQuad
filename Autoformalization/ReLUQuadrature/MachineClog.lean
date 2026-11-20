module

public import Autoformalization.ReLUQuadrature.MachineLoops
public import Autoformalization.ReLUQuadrature.EncodingSize
public import Autoformalization.ReLUQuadrature.MachineRelocationBounds

import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

/-! A literal small-register loop for binary length and architecture ceiling logarithms. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

theorem clog_succ_eq_bits_length (n : ℕ) : Nat.clog 2 (n+1) = n.bits.length := by
  rw [Nat.size_eq_bits_len]
  apply Nat.le_antisymm
  · exact Nat.clog_le_of_le_pow (Nat.lt_size_self n)
  · exact Nat.size_le.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_pow_clog (by decide) (n+1)))

theorem bits_length_div_two (n : ℕ) (hn : 0 < n) :
    n.bits.length = (n/2).bits.length + 1 := by
  have hs : 0 < n.bits.length := by rw [Nat.size_eq_bits_len]; exact Nat.size_pos.mpr hn
  have ht := Nat.div2_bits_eq_tail n
  have hl := congrArg List.length ht
  simp only [Nat.div2_val, List.length_tail] at hl
  omega

/-- Cells4,5,6 hold the shifting value, accumulated bit count, and literalone. -/
def bitLengthInstructions : Program :=
  [.branchZero 4 4, .shiftRight 4 4, .add 5 5 6, .jump 0]

def bitLengthState (frame : MachineState) (value count elapsed : ℕ) : MachineState :=
  { frame with
    pc := 0
    memory := fun a => if a = 4 then value else if a = 5 then count else if a = 6 then 1 else frame.memory a
    elapsed := elapsed
    halted := false }

theorem machineSteps_bitLength_iteration (tail : Program) (oracle : Oracle) (frame : MachineState)
    (value count elapsed : ℕ) (hv : 0 < value) :
    machineSteps (bitLengthInstructions ++ tail) oracle 4 (bitLengthState frame value count elapsed) =
      some (bitLengthState frame (value/2) (count+1)
        (elapsed + (45 + 2*wordLength value + wordLength count))) := by
  simp [machineSteps, machineStep, bitLengthInstructions, bitLengthState,
    MachineState.write, instructionCost, Instruction.immediates, wordLength, Nat.ne_of_gt hv]
  constructor
  · funext a
    by_cases h4 : a=4
    · simp [h4]
    by_cases h5 : a=5
    · simp [h5]
    simp only [h4, h5, ↓reduceIte]
  · omega

theorem machineSteps_bitLength_exit (tail : Program) (oracle : Oracle) (frame : MachineState)
    (count elapsed : ℕ) :
    machineSteps (bitLengthInstructions ++ tail) oracle 1 (bitLengthState frame 0 count elapsed) =
      some { bitLengthState frame 0 count (elapsed+11) with pc := 4 } := by
  simp [machineSteps, machineStep, bitLengthInstructions, bitLengthState,
    instructionCost, Instruction.immediates, wordLength]

/-- Exact nonhalting loop completion, with a bound on all value/counter addressing costs. -/
theorem machineSteps_bitLength (tail : Program) (oracle : Oracle) (frame : MachineState)
    (value count cap elapsed : ℕ) (hv : value ≤ cap) (hc : count + value.bits.length ≤ cap) :
    ∃ finalElapsed : ℕ,
      machineSteps (bitLengthInstructions ++ tail) oracle (4*value.bits.length+1)
        (bitLengthState frame value count elapsed) =
        some { bitLengthState frame 0 (count+value.bits.length) finalElapsed with pc := 4 } ∧
      finalElapsed ≤ elapsed + (48*value.bits.length+11)*wordLength cap := by
  induction value using Nat.strong_induction_on generalizing count elapsed with
  | ind value ih =>
    by_cases hz : value=0
    · subst value
      refine ⟨elapsed+11, ?_, ?_⟩
      · simpa only [Nat.zero_bits, List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.add_zero] using
          machineSteps_bitLength_exit tail oracle frame count elapsed
      · have hw := wordLength_pos cap
        simp only [Nat.zero_bits, List.length_nil, Nat.mul_zero, Nat.zero_add]
        omega
    · have hpos : 0 < value := Nat.pos_of_ne_zero hz
      have hlen := bits_length_div_two value hpos
      have hdiv : value/2 < value := Nat.div_lt_self hpos (by decide)
      have hvc : value/2 ≤ cap := hdiv.le.trans hv
      have hcc : count+1+(value/2).bits.length ≤ cap := by omega
      let nextElapsed := elapsed+(45+2*wordLength value+wordLength count)
      obtain ⟨e, he, hb⟩ := ih (value/2) hdiv (count+1) nextElapsed hvc hcc
      refine ⟨e, ?_, ?_⟩
      · have hf : 4*value.bits.length+1 = 4+(4*(value/2).bits.length+1) := by omega
        rw [hf, machineSteps_add, machineSteps_bitLength_iteration tail oracle frame value count elapsed hpos,
          Option.bind_some, he]
        have hh : count+1+(value/2).bits.length = count+value.bits.length := by omega
        rw [hh]
      · have hw := wordLength_pos cap
        have hvalue := wordLength_mono hv
        have hcount := wordLength_mono (show count ≤ cap by omega)
        have hiter : 45+2*wordLength value+wordLength count ≤ 48*wordLength cap := by omega
        dsimp only [nextElapsed] at hb
        simp only [Nat.add_mul] at hb
        rw [hlen, Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_mul]
        omega

/-- The fixed loop computes the exact ceiling logarithm used by the source width budget. -/
theorem machineSteps_clog_succ (tail : Program) (oracle : Oracle) (frame : MachineState) (value : ℕ) :
    ∃ finalElapsed : ℕ,
      machineSteps (bitLengthInstructions ++ tail) oracle (4*Nat.clog 2 (value+1)+1)
        (bitLengthState frame value 0 frame.elapsed) =
        some { bitLengthState frame 0 (Nat.clog 2 (value+1)) finalElapsed with pc := 4 } ∧
      finalElapsed ≤ frame.elapsed + 118 * wordLength value ^ 2 := by
  have hl : value.bits.length ≤ value := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr value.lt_two_pow_self
  obtain ⟨e, he, hb⟩ := machineSteps_bitLength tail oracle frame value 0
    (value+value.bits.length) frame.elapsed (by omega) (by omega)
  refine ⟨e, ?_, ?_⟩
  · simpa only [clog_succ_eq_bits_length, Nat.zero_add] using he
  · have hv := bits_length_le_wordLength_of_le (Nat.le_refl value)
    have hw := wordLength_pos value
    have hc : wordLength (value+value.bits.length) ≤ 2*wordLength value := by
      have hm := wordLength_mono hl
      have ha := wordLength_add_le value value.bits.length
      omega
    have hx : (48*value.bits.length+11)*wordLength (value+value.bits.length) ≤
        (59*wordLength value)*(2*wordLength value) :=
      Nat.mul_le_mul (by omega) hc
    have hfinal : (48*value.bits.length+11)*wordLength (value+value.bits.length) ≤
        118*wordLength value^2 := by nlinarith only [hx]
    exact hb.trans (Nat.add_le_add_left hfinal _)

end Autoformalization.ReLUQuadrature
