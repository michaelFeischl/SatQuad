module

public import Autoformalization.ReLUQuadrature.MachineLoops
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Size

/-! Stream a canonical power-of-two encoding with actual small-counter instructions. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Registers 0=e, 1=one, 2=zero, 3=countdown. Exit at instruction15 without halting. -/
def powerEncodingPrefix : Program :=
  [.readNatInput 0, .literal 1 1, .literal 2 0, .add 3 0 1,
   .branchZero 3 8, .writeOutput 1, .sub 3 3 1, .jump 4,
   .writeOutput 2, .copy 3 0,
   .branchZero 3 14, .writeOutput 2, .sub 3 3 1, .jump 10,
   .writeOutput 1]

def powerEncodingProgram (tail : Program) : Program := powerEncodingPrefix ++ tail

/-- All unowned memory, answer and query fields are preserved from the supplied frame. -/
def powerEncodingState (frame : MachineState) (pc e remaining : ℕ)
    (input output : List Bool) (elapsed : ℕ) : MachineState :=
  { frame with
    pc := pc
    memory := fun a => if a = 0 then e else if a = 1 then 1 else if a = 2 then 0
      else if a = 3 then remaining else frame.memory a
    input := input
    outputRev := output.reverse
    elapsed := elapsed
    halted := false }

/-- Actual costs of the countdown body and its final zero branch. -/
def powerEncodingLoopCost (bit : Bool) : ℕ → ℕ
  | 0 => if bit then 15 else 17
  | n + 1 => (if bit then 50 else 59) + 2 * wordLength (n + 1) + powerEncodingLoopCost bit n

theorem machineSteps_powerEncoding_loop_cons (tail : Program) (oracle : Oracle)
    (frame : MachineState) (bit : Bool) (e n : ℕ) (input output : List Bool) (elapsed : ℕ) :
    machineSteps (powerEncodingProgram tail) oracle 4
      (powerEncodingState frame (if bit then 4 else 10) e (n + 1) input output elapsed) =
      some (powerEncodingState frame (if bit then 4 else 10) e n input (output ++ [bit])
        (elapsed + ((if bit then 50 else 59) + 2 * wordLength (n + 1)))) := by
  cases bit <;>
    simp [machineSteps, machineStep, powerEncodingProgram, powerEncodingPrefix,
      powerEncodingState, MachineState.write, instructionCost, Instruction.immediates,
      wordLength, List.reverse_append]
  all_goals
    constructor
    · funext a
      by_cases h0 : a = 0
      · simp [h0]
      by_cases h1 : a = 1
      · simp [h1]
      by_cases h2 : a = 2
      · simp [h2]
      by_cases h3 : a = 3
      · simp [h3]
      simp [h0, h1, h2, h3]
    · omega

theorem machineSteps_powerEncoding_loop_zero (tail : Program) (oracle : Oracle)
    (frame : MachineState) (bit : Bool) (e : ℕ) (input output : List Bool) (elapsed : ℕ) :
    machineSteps (powerEncodingProgram tail) oracle 1
      (powerEncodingState frame (if bit then 4 else 10) e 0 input output elapsed) =
      some (powerEncodingState frame (if bit then 8 else 14) e 0 input output
        (elapsed + powerEncodingLoopCost bit 0)) := by
  cases bit <;>
    simp [machineSteps, machineStep, powerEncodingProgram, powerEncodingPrefix,
      powerEncodingState, powerEncodingLoopCost, instructionCost, Instruction.immediates, wordLength]

theorem machineSteps_powerEncoding_loop (tail : Program) (oracle : Oracle)
    (frame : MachineState) (bit : Bool) (e n : ℕ) (input output : List Bool) (elapsed : ℕ) :
    machineSteps (powerEncodingProgram tail) oracle (4 * n + 1)
      (powerEncodingState frame (if bit then 4 else 10) e n input output elapsed) =
      some (powerEncodingState frame (if bit then 8 else 14) e 0 input
        (output ++ List.replicate n bit) (elapsed + powerEncodingLoopCost bit n)) := by
  induction n generalizing output elapsed with
  | zero => simpa only [Nat.mul_zero, Nat.zero_add, List.replicate_zero, List.append_nil] using
      machineSteps_powerEncoding_loop_zero tail oracle frame bit e input output elapsed
  | succ n ih =>
      have hfuel : 4 * (n + 1) + 1 = 4 + (4 * n + 1) := by omega
      rw [hfuel, machineSteps_add, machineSteps_powerEncoding_loop_cons, Option.bind_some, ih]
      simp only [powerEncodingLoopCost, List.replicate_succ, List.append_assoc,
        List.cons_append, List.nil_append, Nat.add_assoc]

theorem bits_two_pow (e : ℕ) : (2 ^ e).bits = List.replicate e false ++ [true] := by
  induction e with
  | zero => rfl
  | succ e ih =>
      rw [pow_succ', Nat.bit0_bits _ (Nat.two_pow_pos e).ne', ih, List.replicate_succ,
        List.cons_append]

theorem encodeNat_two_pow (e : ℕ) :
    encodeNat (2 ^ e) = List.replicate (e + 1) true ++ [false] ++ List.replicate e false ++ [true] := by
  simp only [encodeNat, bits_two_pow, List.length_append, List.length_replicate,
    List.length_singleton, List.append_assoc]

/-- Entry preserves the supplied frame except for control and the explicitly supplied input. -/
def powerEncodingEntry (frame : MachineState) (e : ℕ) (rest : List Bool) : MachineState :=
  { frame with pc := 0, input := encodeNat e ++ rest, halted := false }

theorem machineSteps_powerEncoding_init (tail : Program) (oracle : Oracle)
    (frame : MachineState) (e : ℕ) (rest : List Bool) :
    machineSteps (powerEncodingProgram tail) oracle 4 (powerEncodingEntry frame e rest) =
      some (powerEncodingState frame 4 e (e + 1) rest frame.outputBits
        (frame.elapsed + (33 + 2 * e.bits.length + 2 * wordLength e))) := by
  simp [machineSteps, machineStep, powerEncodingProgram, powerEncodingPrefix, powerEncodingEntry,
    powerEncodingState, MachineState.write, instructionCost, Instruction.immediates,
    machineReadCost, wordLength, MachineState.outputBits]
  constructor
  · funext a
    by_cases h0 : a = 0
    · simp [h0]
    by_cases h1 : a = 1
    · simp [h1]
    by_cases h2 : a = 2
    · simp [h2]
    by_cases h3 : a = 3
    · simp [h3]
    simp [h0, h1, h2, h3]
  · omega

theorem machineSteps_powerEncoding_delimiter (tail : Program) (oracle : Oracle)
    (frame : MachineState) (e : ℕ) (input output : List Bool) (elapsed : ℕ) :
    machineSteps (powerEncodingProgram tail) oracle 2 (powerEncodingState frame 8 e 0 input output elapsed) =
      some (powerEncodingState frame 10 e e input (output ++ [false])
        (elapsed + (26 + wordLength e))) := by
  simp [machineSteps, machineStep, powerEncodingProgram, powerEncodingPrefix,
    powerEncodingState, MachineState.write, instructionCost, Instruction.immediates,
    wordLength, List.reverse_append]
  constructor
  · funext a
    by_cases h0 : a = 0
    · simp [h0]
    by_cases h1 : a = 1
    · simp [h1]
    by_cases h2 : a = 2
    · simp [h2]
    by_cases h3 : a = 3
    · simp [h3]
    simp [h0, h1, h2, h3]
  · omega

theorem machineSteps_powerEncoding_last (tail : Program) (oracle : Oracle)
    (frame : MachineState) (e : ℕ) (input output : List Bool) (elapsed : ℕ) :
    machineSteps (powerEncodingProgram tail) oracle 1 (powerEncodingState frame 14 e 0 input output elapsed) =
      some (powerEncodingState frame 15 e 0 input (output ++ [true]) (elapsed + 12)) := by
  simp [machineSteps, machineStep, powerEncodingProgram, powerEncodingPrefix,
    powerEncodingState, instructionCost, Instruction.immediates, wordLength, List.reverse_append]

/-- Exact nonhalting prefix cost, without any charge for a later output flush. -/
def powerEncodingCost (e : ℕ) : ℕ :=
  71 + 2 * e.bits.length + 3 * wordLength e +
    powerEncodingLoopCost true (e + 1) + powerEncodingLoopCost false e

/-- The arbitrary following instruction tail is not executed; exit is running at PC15. -/
theorem machineSteps_powerEncoding_prefix (tail : Program) (oracle : Oracle)
    (frame : MachineState) (e : ℕ) (rest : List Bool) :
    machineSteps (powerEncodingProgram tail) oracle (8 * e + 13) (powerEncodingEntry frame e rest) =
      some (powerEncodingState frame 15 e 0 rest (frame.outputBits ++ encodeNat (2 ^ e))
        (frame.elapsed + powerEncodingCost e)) := by
  have hfuel : 8 * e + 13 = 4 + ((4 * (e + 1) + 1) + (2 + ((4 * e + 1) + 1))) := by omega
  have htrue := machineSteps_powerEncoding_loop tail oracle frame true e
  have hfalse := machineSteps_powerEncoding_loop tail oracle frame false e
  simp only [ite_true] at htrue
  simp only [Bool.false_eq_true, ite_false] at hfalse
  rw [hfuel, machineSteps_add, machineSteps_powerEncoding_init, Option.bind_some,
    machineSteps_add, htrue, Option.bind_some,
    machineSteps_add, machineSteps_powerEncoding_delimiter, Option.bind_some,
    machineSteps_add, hfalse, Option.bind_some,
    machineSteps_powerEncoding_last]
  simp only [powerEncodingCost, encodeNat_two_pow, List.append_assoc]
  congr 2
  omega

theorem bits_length_le_wordLength (n : ℕ) : n.bits.length ≤ wordLength n := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_log2_self

theorem powerEncodingLoopCost_le (bit : Bool) (n N : ℕ) (h : n ≤ N) :
    powerEncodingLoopCost bit n ≤ 17 + (59 + 2 * wordLength N) * n := by
  induction n with
  | zero => cases bit <;> simp [powerEncodingLoopCost]
  | succ n ih =>
      have hi := ih (by omega)
      have hw := wordLength_mono h
      cases bit <;> simp only [powerEncodingLoopCost, Bool.false_eq_true, ite_false,
        ite_true, Nat.mul_add, Nat.mul_one] at * <;> omega

/-- Linear streaming cost, with logarithmic costs for the small countdown counters. -/
theorem powerEncodingCost_le (e : ℕ) :
    powerEncodingCost e ≤ 200 * (e + 1) * wordLength (e + 2) := by
  have ht := powerEncodingLoopCost_le true (e + 1) (e + 2) (by omega)
  have hf := powerEncodingLoopCost_le false e (e + 2) (by omega)
  have hb := bits_length_le_wordLength e
  have hw := wordLength_mono (show e ≤ e + 2 by omega)
  have hpos : 1 ≤ wordLength (e + 2) := by unfold wordLength; omega
  unfold powerEncodingCost
  nlinarith

/-- The standalone wrapper halts once, paying for the complete existing and new output. -/
def powerEncodingResult (frame : MachineState) (e : ℕ) (rest : List Bool) : MachineState :=
  { powerEncodingState frame 16 e 0 rest (frame.outputBits ++ encodeNat (2 ^ e))
      (frame.elapsed + powerEncodingCost e + 13 + 2 * e + frame.outputBits.length)
    with halted := true }

theorem machineSteps_powerEncoding_halt (oracle : Oracle) (frame : MachineState)
    (e : ℕ) (rest : List Bool) :
    machineSteps (powerEncodingProgram [.halt]) oracle 1
      (powerEncodingState frame 15 e 0 rest (frame.outputBits ++ encodeNat (2 ^ e))
        (frame.elapsed + powerEncodingCost e)) = some (powerEncodingResult frame e rest) := by
  simp [machineSteps, machineStep, powerEncodingProgram, powerEncodingPrefix,
    powerEncodingState, powerEncodingResult, instructionCost, Instruction.immediates,
    wordLength, encodeNat_two_pow, List.length_append, List.length_replicate]
  omega

/-- Complete run from an arbitrary framed input, with a single final halt. -/
theorem machineRunFrom_powerEncoding (oracle : Oracle) (frame : MachineState)
    (e : ℕ) (rest : List Bool) :
    machineRunFrom (powerEncodingProgram [.halt]) oracle (8 * e + 14)
      (powerEncodingEntry frame e rest) = some (powerEncodingResult frame e rest) := by
  apply machineRunFrom_of_steps _ _ _ _ _ _ rfl
  have hfuel : 8 * e + 14 = (8 * e + 13) + 1 := by omega
  rw [hfuel, machineSteps_add, machineSteps_powerEncoding_prefix, Option.bind_some,
    machineSteps_powerEncoding_halt]

/-- Fixed finite program, independent of the exponent and the arbitrary input suffix. -/
theorem machineRun_powerEncoding (oracle : Oracle) (e : ℕ) (rest : List Bool) :
    machineRun (powerEncodingProgram [.halt]) oracle (8 * e + 14) (encodeNat e ++ rest) =
      some (powerEncodingResult (initialState []) e rest) :=
  machineRunFrom_powerEncoding oracle (initialState []) e rest

/-- Combined actual-execution semantics and cost; oracle state and unowned memory survive. -/
theorem machineSteps_powerEncoding_spec (tail : Program) (oracle : Oracle)
    (frame : MachineState) (e : ℕ) (rest : List Bool) :
    ∃ result, machineSteps (powerEncodingProgram tail) oracle (8 * e + 13)
        (powerEncodingEntry frame e rest) = some result ∧
      result.pc = 15 ∧ result.halted = false ∧ result.input = rest ∧
      result.outputBits = frame.outputBits ++ encodeNat (2 ^ e) ∧
      result.answer = frame.answer ∧ result.queryRev = frame.queryRev ∧
      result.queriesRev = frame.queriesRev ∧
      (∀ a, 4 ≤ a → result.memory a = frame.memory a) ∧
      result.elapsed ≤ frame.elapsed + 200 * (e + 1) * wordLength (e + 2) := by
  refine ⟨_, machineSteps_powerEncoding_prefix tail oracle frame e rest, ?_⟩
  simp only [powerEncodingState, MachineState.outputBits, List.reverse_reverse,
    true_and]
  constructor
  · intro a ha
    simp only [show a ≠ 0 by omega, show a ≠ 1 by omega, show a ≠ 2 by omega,
      show a ≠ 3 by omega, ite_false]
  · exact Nat.add_le_add_left (powerEncodingCost_le e) _

/-- End-to-end output, suffix, zero oracle calls, and cost for the fixed standalone program. -/
theorem machineRun_powerEncoding_spec (oracle : Oracle) (e : ℕ) (rest : List Bool) :
    ∃ result, machineRun (powerEncodingProgram [.halt]) oracle (8 * e + 14)
        (encodeNat e ++ rest) = some result ∧
      result.halted = true ∧ result.input = rest ∧
      result.outputBits = encodeNat (2 ^ e) ∧ result.queries = [] ∧
      result.elapsed ≤ 220 * (e + 1) * wordLength (e + 2) := by
  refine ⟨_, machineRun_powerEncoding oracle e rest, ?_⟩
  simp only [powerEncodingResult, powerEncodingState, initialState,
    MachineState.outputBits, MachineState.queries, List.reverse_nil,
    List.nil_append, List.reverse_reverse, List.length_nil, Nat.zero_add,
    Nat.add_zero, true_and]
  have hcost := powerEncodingCost_le e
  have hpos : 1 ≤ wordLength (e + 2) := by unfold wordLength; omega
  nlinarith

end Autoformalization.ReLUQuadrature
