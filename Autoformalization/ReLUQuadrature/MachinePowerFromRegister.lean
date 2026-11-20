module

public import Autoformalization.ReLUQuadrature.MachinePowerEncoding

/-! The verified power stream body entered at pc1, with its exponent already in register0. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Entry at pc1 skips the input-reading instruction; only register0 is an explicit input. -/
def powerRegisterEntry (frame : MachineState) (e : ℕ) : MachineState :=
  { frame with
    pc := 1
    memory := fun a => if a = 0 then e else frame.memory a
    halted := false }

/-- The three executed initialization instructions leave the input stream untouched. -/
theorem machineSteps_powerRegister_init (tail : Program) (oracle : Oracle)
    (frame : MachineState) (e : ℕ) :
    machineSteps (powerEncodingProgram tail) oracle 3 (powerRegisterEntry frame e) =
      some (powerEncodingState frame 4 e (e + 1) frame.input frame.outputBits
        (frame.elapsed + (28 + wordLength e))) := by
  simp [machineSteps, machineStep, powerEncodingProgram, powerEncodingPrefix, powerRegisterEntry,
    powerEncodingState, MachineState.write, instructionCost, Instruction.immediates,
    wordLength, MachineState.outputBits]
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

/-- Actual cost from pc1 through pc14, without reading input or flushing the output. -/
def powerRegisterCost (e : ℕ) : ℕ :=
  66 + 2 * wordLength e +
    powerEncodingLoopCost true (e + 1) + powerEncodingLoopCost false e

def powerRegisterResult (frame : MachineState) (e : ℕ) : MachineState :=
  powerEncodingState frame 15 e 0 frame.input (frame.outputBits ++ encodeNat (2 ^ e))
    (frame.elapsed + powerRegisterCost e)

/-- The complete real body emits encodeNat(2^e) using small counters, with no input read. -/
theorem machineSteps_powerRegister (tail : Program) (oracle : Oracle)
    (frame : MachineState) (e : ℕ) :
    machineSteps (powerEncodingProgram tail) oracle (8 * e + 12) (powerRegisterEntry frame e) =
      some (powerRegisterResult frame e) := by
  have hfuel : 8 * e + 12 = 3 + ((4 * (e + 1) + 1) + (2 + ((4 * e + 1) + 1))) := by omega
  have htrue := machineSteps_powerEncoding_loop tail oracle frame true e
  have hfalse := machineSteps_powerEncoding_loop tail oracle frame false e
  simp only [ite_true] at htrue
  simp only [Bool.false_eq_true, ite_false] at hfalse
  rw [hfuel, machineSteps_add, machineSteps_powerRegister_init, Option.bind_some,
    machineSteps_add, htrue, Option.bind_some,
    machineSteps_add, machineSteps_powerEncoding_delimiter, Option.bind_some,
    machineSteps_add, hfalse, Option.bind_some, machineSteps_powerEncoding_last]
  simp only [powerRegisterResult, powerRegisterCost, encodeNat_two_pow, List.append_assoc]
  congr 2
  omega

/-- Skipping the read saves exactly its actual bit-transfer and addressing charge. -/
theorem powerRegisterCost_add_read (e : ℕ) :
    powerRegisterCost e + (5 + 2 * e.bits.length + wordLength e) = powerEncodingCost e := by
  unfold powerRegisterCost powerEncodingCost
  omega

/-- Linear output-length cost, with logarithmic small-counter arithmetic and addressing. -/
theorem powerRegisterCost_le (e : ℕ) :
    powerRegisterCost e ≤ 200 * (e + 1) * wordLength (e + 2) := by
  have h := powerEncodingCost_le e
  have he := powerRegisterCost_add_read e
  omega

/-- Streams and unowned memory survive; register0 retains the explicitly supplied exponent. -/
theorem powerRegisterResult_frame (frame : MachineState) (e : ℕ) :
    (powerRegisterResult frame e).pc = 15 ∧
    (powerRegisterResult frame e).halted = false ∧
    (powerRegisterResult frame e).input = frame.input ∧
    (powerRegisterResult frame e).answer = frame.answer ∧
    (powerRegisterResult frame e).queryRev = frame.queryRev ∧
    (powerRegisterResult frame e).queriesRev = frame.queriesRev ∧
    (powerRegisterResult frame e).outputBits = frame.outputBits ++ encodeNat (2 ^ e) ∧
    (powerRegisterResult frame e).memory 0 = e ∧
    (∀ a, 4 ≤ a → (powerRegisterResult frame e).memory a = frame.memory a) ∧
    (powerRegisterResult frame e).elapsed = frame.elapsed + powerRegisterCost e := by
  simp only [powerRegisterResult, powerEncodingState, MachineState.outputBits,
    List.reverse_reverse, ↓reduceIte, true_and, and_true]
  intro a ha
  simp only [show a ≠ 0 by omega, show a ≠ 1 by omega, show a ≠ 2 by omega,
    show a ≠ 3 by omega, ite_false]

/-- The entry representation adds no execution step when the caller is already at the body. -/
theorem powerRegisterEntry_eq (frame : MachineState) (hpc : frame.pc = 1)
    (hrun : frame.halted = false) : powerRegisterEntry frame (frame.memory 0) = frame := by
  unfold powerRegisterEntry
  have hm : (fun a => if a = 0 then frame.memory 0 else frame.memory a) = frame.memory := by
    funext a
    by_cases ha : a = 0 <;> simp [ha]
  simp only [hm, ← hpc, ← hrun]

/-- Direct entry from the actual caller state uses its register0, with no hidden loading operation. -/
theorem machineSteps_powerRegister_from_state (tail : Program) (oracle : Oracle)
    (frame : MachineState) (hpc : frame.pc = 1) (hrun : frame.halted = false) :
    machineSteps (powerEncodingProgram tail) oracle (8 * frame.memory 0 + 12) frame =
      some (powerRegisterResult frame (frame.memory 0)) := by
  simpa only [powerRegisterEntry_eq frame hpc hrun] using
    machineSteps_powerRegister tail oracle frame (frame.memory 0)

/-- Actual successful register-driven execution, preserved streams and exact-cost upper bound. -/
theorem machineSteps_powerRegister_spec (tail : Program) (oracle : Oracle)
    (frame : MachineState) (hpc : frame.pc = 1) (hrun : frame.halted = false) :
    ∃ result,
      machineSteps (powerEncodingProgram tail) oracle (8 * frame.memory 0 + 12) frame = some result ∧
      result.pc = 15 ∧ result.halted = false ∧ result.input = frame.input ∧
      result.answer = frame.answer ∧ result.queryRev = frame.queryRev ∧
      result.queriesRev = frame.queriesRev ∧
      result.outputBits = frame.outputBits ++ encodeNat (2 ^ frame.memory 0) ∧
      result.memory 0 = frame.memory 0 ∧
      (∀ a, 4 ≤ a → result.memory a = frame.memory a) ∧
      result.elapsed ≤ frame.elapsed + 200 * (frame.memory 0 + 1) * wordLength (frame.memory 0 + 2) := by
  have hf := powerRegisterResult_frame frame (frame.memory 0)
  refine ⟨_, machineSteps_powerRegister_from_state tail oracle frame hpc hrun,
    hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, ?_⟩
  exact Nat.add_le_add_left (powerRegisterCost_le (frame.memory 0)) frame.elapsed

end Autoformalization.ReLUQuadrature
