module

public import Autoformalization.ReLUQuadrature.MachinePowerEncoding
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-! A fixed shift-and-add multiplication block on the frozen bit-cost machine. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Registers 0,1,2 hold multiplicand, multiplier, accumulator; 3=one and 4=scratch.
Exit at PC7 is nonhalting. Every instruction and target is independent of the operands. -/
def multiplyPrefix : Program :=
  [.branchZero 1 7, .bitAnd 4 1 3, .branchZero 4 4, .add 2 2 0,
   .shiftRight 1 1, .shiftLeft 0 0, .jump 0]

def multiplyProgram (tail : Program) : Program := multiplyPrefix ++ tail

def multiplyState (frame : MachineState) (pc a b r low elapsed : ℕ) : MachineState :=
  { frame with
    pc := pc
    memory := fun j => if j = 0 then a else if j = 1 then b else if j = 2 then r
      else if j = 3 then 1 else if j = 4 then low else frame.memory j
    elapsed := elapsed
    halted := false }

/-- Literal cost of the six-instruction even or seven-instruction odd iteration. -/
def multiplyIterationCost (a b r : ℕ) : ℕ :=
  62 + 3 * wordLength b + wordLength a +
    if b % 2 = 0 then 0 else 12 + wordLength r + wordLength a

theorem machineSteps_multiply_zero (tail : Program) (oracle : Oracle)
    (frame : MachineState) (a r low elapsed : ℕ) :
    machineSteps (multiplyProgram tail) oracle 1 (multiplyState frame 0 a 0 r low elapsed) =
      some (multiplyState frame 7 a 0 r low (elapsed + 9)) := by
  simp [machineSteps, machineStep, multiplyProgram, multiplyPrefix, multiplyState,
    instructionCost, Instruction.immediates, wordLength]

theorem machineSteps_multiply_test (tail : Program) (oracle : Oracle)
    (frame : MachineState) (a b r low elapsed : ℕ) (hb : b ≠ 0) :
    machineSteps (multiplyProgram tail) oracle 2 (multiplyState frame 0 a b r low elapsed) =
      some (multiplyState frame 2 a b r (b % 2) (elapsed + 20 + 2 * wordLength b)) := by
  simp [machineSteps, machineStep, multiplyProgram, multiplyPrefix, multiplyState,
    MachineState.write, instructionCost, Instruction.immediates, wordLength, hb,
    Nat.land_eq, Nat.and_comm b 1, Nat.one_and_eq_mod_two]
  constructor
  · funext j
    by_cases hj : j < 5
    · interval_cases j <;> simp
    · have h0 : j ≠ 0 := by omega
      have h1 : j ≠ 1 := by omega
      have h2 : j ≠ 2 := by omega
      have h3 : j ≠ 3 := by omega
      have h4 : j ≠ 4 := by omega
      simp [h0, h1, h2, h3, h4]
  · omega
theorem machineSteps_multiply_add (tail : Program) (oracle : Oracle)
    (frame : MachineState) (a b r elapsed : ℕ) :
    machineSteps (multiplyProgram tail) oracle (if b % 2 = 0 then 1 else 2)
      (multiplyState frame 2 a b r (b % 2) elapsed) =
      some (multiplyState frame 4 a b (r + if b % 2 = 0 then 0 else a) (b % 2)
        (elapsed + 13 + if b % 2 = 0 then 0 else 12 + wordLength r + wordLength a)) := by
  by_cases hmod : b % 2 = 0
  · simp [machineSteps, machineStep, multiplyProgram, multiplyPrefix, multiplyState,
      instructionCost, Instruction.immediates, wordLength, hmod]
  · have hmod1 : b % 2 = 1 := by omega
    simp [machineSteps, machineStep, multiplyProgram, multiplyPrefix, multiplyState,
      MachineState.write, instructionCost, Instruction.immediates, wordLength, hmod1]
    constructor
    · funext j
      by_cases hj : j < 5
      · interval_cases j <;> simp
      · have h0 : j ≠ 0 := by omega
        have h1 : j ≠ 1 := by omega
        have h2 : j ≠ 2 := by omega
        have h3 : j ≠ 3 := by omega
        have h4 : j ≠ 4 := by omega
        simp [h0, h1, h2, h3, h4]
    · omega
theorem machineSteps_multiply_shift (tail : Program) (oracle : Oracle)
    (frame : MachineState) (a b r low elapsed : ℕ) :
    machineSteps (multiplyProgram tail) oracle 3 (multiplyState frame 4 a b r low elapsed) =
      some (multiplyState frame 0 (2 * a) (b / 2) r low
        (elapsed + 29 + wordLength b + wordLength a)) := by
  simp [machineSteps, machineStep, multiplyProgram, multiplyPrefix, multiplyState,
    MachineState.write, instructionCost, Instruction.immediates, wordLength]
  constructor
  · funext j
    by_cases hj : j < 5
    · interval_cases j <;> simp
    · have h0 : j ≠ 0 := by omega
      have h1 : j ≠ 1 := by omega
      have h2 : j ≠ 2 := by omega
      have h3 : j ≠ 3 := by omega
      have h4 : j ≠ 4 := by omega
      simp [h0, h1, h2, h3, h4]
  · omega
theorem machineSteps_multiply_iteration (tail : Program) (oracle : Oracle)
    (frame : MachineState) (a b r low elapsed : ℕ) (hb : b ≠ 0) :
    machineSteps (multiplyProgram tail) oracle (if b % 2 = 0 then 6 else 7)
      (multiplyState frame 0 a b r low elapsed) =
      some (multiplyState frame 0 (2 * a) (b / 2)
        (r + if b % 2 = 0 then 0 else a) (b % 2)
        (elapsed + multiplyIterationCost a b r)) := by
  have hfuel : (if b % 2 = 0 then 6 else 7) = 2 + ((if b % 2 = 0 then 1 else 2) + 3) := by
    split <;> rfl
  rw [hfuel, machineSteps_add, machineSteps_multiply_test tail oracle frame a b r low elapsed hb,
    Option.bind_some, machineSteps_add, machineSteps_multiply_add, Option.bind_some,
    machineSteps_multiply_shift]
  congr 2
  unfold multiplyIterationCost
  split <;> omega

/-- Actual number of instructions, including the final zero branch. -/
def multiplyFuel (b : ℕ) : ℕ :=
  if _h : b = 0 then 1 else (if b % 2 = 0 then 6 else 7) + multiplyFuel (b / 2)
termination_by b
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

/-- Literal sum of per-instruction costs along the data-dependent branch path. -/
def multiplyCost (a b r : ℕ) : ℕ :=
  if _h : b = 0 then 9 else
    multiplyIterationCost a b r + multiplyCost (2 * a) (b / 2) (r + if b % 2 = 0 then 0 else a)
termination_by b
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

/-- Expected full exit state, with every recursion justified by an actual loop iteration. -/
def multiplyResult (frame : MachineState) (a b r low elapsed : ℕ) : MachineState :=
  if _h : b = 0 then multiplyState frame 7 a 0 r low (elapsed + 9) else
    multiplyResult frame (2 * a) (b / 2) (r + if b % 2 = 0 then 0 else a) (b % 2)
      (elapsed + multiplyIterationCost a b r)
termination_by b
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

/-- Exact execution of the fixed nonhalting block, with an arbitrary untouched tail. -/
theorem machineSteps_multiply (tail : Program) (oracle : Oracle) (frame : MachineState)
    (a b r low elapsed : ℕ) :
    machineSteps (multiplyProgram tail) oracle (multiplyFuel b)
      (multiplyState frame 0 a b r low elapsed) = some (multiplyResult frame a b r low elapsed) := by
  induction b using Nat.strong_induction_on generalizing a r low elapsed with
  | ind b ih =>
      by_cases hb : b = 0
      · subst b
        simpa only [multiplyFuel, multiplyResult, ↓reduceDIte] using
          machineSteps_multiply_zero tail oracle frame a r low elapsed
      · rw [multiplyFuel, dite_eq_right hb, machineSteps_add,
          machineSteps_multiply_iteration tail oracle frame a b r low elapsed hb, Option.bind_some,
          multiplyResult, dite_eq_right hb]
        exact ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by decide)) _ _ _ _

/-- The elapsed time in the proved full execution is precisely the derived cost sum. -/
theorem multiplyResult_elapsed (frame : MachineState) (a b r low elapsed : ℕ) :
    (multiplyResult frame a b r low elapsed).elapsed = elapsed + multiplyCost a b r := by
  induction b using Nat.strong_induction_on generalizing a r low elapsed with
  | ind b ih =>
      by_cases hb : b = 0
      · subst b
        simp only [multiplyResult, multiplyCost, ↓reduceDIte, multiplyState]
      · rw [multiplyResult, dite_eq_right hb, multiplyCost, dite_eq_right hb,
          ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by decide))]
        omega

/-- The accumulator invariant is exact natural multiplication, including zero operands. -/
theorem multiplyResult_accumulator (frame : MachineState) (a b r low elapsed : ℕ) :
    (multiplyResult frame a b r low elapsed).memory 2 = r + a * b := by
  induction b using Nat.strong_induction_on generalizing a r low elapsed with
  | ind b ih =>
      by_cases hb : b = 0
      · subst b
        simp [multiplyResult, multiplyState]
      · rw [multiplyResult, dite_eq_right hb,
          ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by decide))]
        have hdiv := Nat.mod_add_div b 2
        by_cases hmod : b % 2 = 0
        · simp only [hmod, ite_true, Nat.add_zero]
          nlinarith
        · have hmod1 : b % 2 = 1 := by omega
          simp only [hmod, ite_false]
          nlinarith

/-- All I/O and memory outside scratch registers0..4 is preserved. -/
theorem multiplyResult_frame (frame : MachineState) (a b r low elapsed : ℕ) :
    let result := multiplyResult frame a b r low elapsed
    result.pc = 7 ∧ result.halted = false ∧ result.memory 1 = 0 ∧
    result.input = frame.input ∧ result.answer = frame.answer ∧
    result.outputRev = frame.outputRev ∧ result.queryRev = frame.queryRev ∧
    result.queriesRev = frame.queriesRev ∧ (∀ j, 5 ≤ j → result.memory j = frame.memory j) := by
  induction b using Nat.strong_induction_on generalizing a r low elapsed with
  | ind b ih =>
      by_cases hb : b = 0
      · subst b
        simp [multiplyResult, multiplyState]
        intro j hj
        simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
          show j ≠ 3 by omega, show j ≠ 4 by omega, ite_false]
      · rw [multiplyResult, dite_eq_right hb]
        exact ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by decide)) _ _ _ _

private theorem wordLength_le_of_lt_pow {x K : ℕ} (hx : x < 2 ^ K) :
    wordLength x ≤ K + 1 := by
  have hbits : x.bits.length ≤ K := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hx
  exact (wordLength_le_bits_length_add_one x).trans (Nat.add_le_add_right hbits 1)

/-- All intermediate growing multiplicands and accumulators are included in the cost bound. -/
theorem multiplyCost_le_pow (a b r K n : ℕ)
    (ha : a < 2 ^ K) (hb : b < 2 ^ n) (hr : r < 2 ^ K) :
    multiplyCost a b r ≤ 100 * (n + 1) * (K + n + 2) := by
  induction n generalizing a b r K with
  | zero =>
      have hb0 : b = 0 := by simp only [pow_zero] at hb; omega
      subst b
      rw [multiplyCost, dite_eq_left rfl]
      omega
  | succ n ih =>
      by_cases hb0 : b = 0
      · subst b
        rw [multiplyCost, dite_eq_left rfl]
        nlinarith
      · have ha' : 2 * a < 2 ^ (K + 1) := by rw [pow_succ']; omega
        have hr' : (r + if b % 2 = 0 then 0 else a) < 2 ^ (K + 1) := by
          rw [pow_succ']
          split <;> omega
        have hb' : b / 2 < 2 ^ n := by
          rw [pow_succ'] at hb
          omega
        have hi := ih (2 * a) (b / 2) (r + if b % 2 = 0 then 0 else a) (K + 1) ha' hb' hr'
        have hwa := wordLength_le_of_lt_pow ha
        have hwb := wordLength_le_of_lt_pow hb
        have hwr := wordLength_le_of_lt_pow hr
        have hbody : multiplyIterationCost a b r ≤ 100 * (K + n + 3) := by
          unfold multiplyIterationCost
          split <;> omega
        rw [multiplyCost, dite_eq_right hb0]
        nlinarith

/-- Bit complexity in the original operands, including every growing-word operation. -/
theorem multiplyCost_le (a b r : ℕ) :
    multiplyCost a b r ≤
      200 * (b.bits.length + 1) * (wordLength a + wordLength b + wordLength r + 1) := by
  have ha0 : a < 2 ^ wordLength a := Nat.lt_log2_self
  have hr0 : r < 2 ^ wordLength r := Nat.lt_log2_self
  have ha : a < 2 ^ (wordLength a + wordLength r) :=
    Nat.lt_of_lt_of_le ha0 (Nat.pow_le_pow_right (by decide) (by omega))
  have hr : r < 2 ^ (wordLength a + wordLength r) :=
    Nat.lt_of_lt_of_le hr0 (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : b < 2 ^ b.bits.length := by rw [Nat.size_eq_bits_len]; exact Nat.lt_size_self b
  have hbound := multiplyCost_le_pow a b r _ _ ha hb hr
  have hbits := bits_length_le_wordLength b
  nlinarith

theorem multiplyFuel_le_pow (b n : ℕ) (hb : b < 2 ^ n) : multiplyFuel b ≤ 7 * n + 1 := by
  induction n generalizing b with
  | zero =>
      have hb0 : b = 0 := by simp only [pow_zero] at hb; omega
      subst b
      simp only [multiplyFuel, ↓reduceDIte, Nat.mul_zero, Nat.zero_add, Nat.le_refl]
  | succ n ih =>
      by_cases hb0 : b = 0
      · subst b
        simp only [multiplyFuel, ↓reduceDIte]
        omega
      · have hb' : b / 2 < 2 ^ n := by rw [pow_succ'] at hb; omega
        have hi := ih _ hb'
        rw [multiplyFuel, dite_eq_right hb0]
        split <;> omega

theorem multiplyFuel_le (b : ℕ) : multiplyFuel b ≤ 7 * b.bits.length + 1 := by
  apply multiplyFuel_le_pow
  rw [Nat.size_eq_bits_len]
  exact Nat.lt_size_self b

/-- Public recursion equation, usable without unfolding the well-founded implementation. -/
theorem multiplyFuel_eq (b : ℕ) :
    multiplyFuel b = if b = 0 then 1 else (if b % 2 = 0 then 6 else 7) + multiplyFuel (b / 2) := by
  rw [multiplyFuel]
  split <;> rfl

/-- Public cost equation for reducing concrete execution costs. -/
theorem multiplyCost_eq (a b r : ℕ) :
    multiplyCost a b r = if b = 0 then 9 else multiplyIterationCost a b r +
      multiplyCost (2 * a) (b / 2) (r + if b % 2 = 0 then 0 else a) := by
  rw [multiplyCost]
  split <;> rfl

/-- Actual nonhalting multiplication, exact accumulator, untouched I/O and bounded bit cost. -/
theorem machineSteps_multiply_spec (tail : Program) (oracle : Oracle)
    (frame : MachineState) (a b r low : ℕ) :
    ∃ fuel result, fuel ≤ 7 * b.bits.length + 1 ∧
      machineSteps (multiplyProgram tail) oracle fuel
        (multiplyState frame 0 a b r low frame.elapsed) = some result ∧
      result.pc = 7 ∧ result.halted = false ∧ result.memory 1 = 0 ∧ result.memory 2 = r + a * b ∧
      result.input = frame.input ∧ result.answer = frame.answer ∧
      result.outputRev = frame.outputRev ∧ result.queryRev = frame.queryRev ∧
      result.queriesRev = frame.queriesRev ∧
      (∀ j, 5 ≤ j → result.memory j = frame.memory j) ∧
      result.elapsed ≤ frame.elapsed +
        200 * (b.bits.length + 1) * (wordLength a + wordLength b + wordLength r + 1) := by
  refine ⟨multiplyFuel b, _, multiplyFuel_le b,
    machineSteps_multiply tail oracle frame a b r low frame.elapsed, ?_⟩
  have hf := multiplyResult_frame frame a b r low frame.elapsed
  refine ⟨hf.1, hf.2.1, hf.2.2.1, multiplyResult_accumulator frame a b r low frame.elapsed,
    hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2, ?_⟩
  rw [multiplyResult_elapsed]
  exact Nat.add_le_add_left (multiplyCost_le a b r) _

end Autoformalization.ReLUQuadrature
