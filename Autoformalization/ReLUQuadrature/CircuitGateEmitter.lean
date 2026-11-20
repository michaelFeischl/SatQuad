module

public import Autoformalization.ReLUQuadrature.MachineLoops
public import Autoformalization.ReLUQuadrature.EncodingSize

/-! Literal output programs for the frozen tagged gate records in circuit serialization. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

def fixedGateBytes (value : Bool) : List Bool := [false, false, value]
def notGateBytes (a : ℕ) : List Bool := [false, true] ++ encodeNat a
def andGateBytes (a b : ℕ) : List Bool := [true, false] ++ encodeNat a ++ encodeNat b

@[simp] theorem fixedGateBytes_eq_encode (n : ℕ) (value : Bool) :
    fixedGateBytes value = (Gate.fixed value : Gate n).encode := rfl

@[simp] theorem notGateBytes_eq_encode {n : ℕ} (a : Fin n) :
    notGateBytes a.val = (Gate.not a).encode := rfl

@[simp] theorem andGateBytes_eq_encode {n : ℕ} (a b : Fin n) :
    andGateBytes a.val b.val = (Gate.and a b).encode := rfl

/-- Registers 9 and 10 contain input indices; fixed gates use register 9 as a polarity. -/
def gateRecordInputState (frame : MachineState) (a b : ℕ) : MachineState :=
  { frame with
    pc := 0
    memory := fun i => if i = 9 then a else if i = 10 then b else frame.memory i
    halted := false }

/-- Only scratch 11 changes relative to the explicitly initialized input frame. -/
def gateRecordOutputState (frame : MachineState) (a b pc scratch cost : ℕ)
    (bytes : List Bool) : MachineState :=
  { frame with
    pc := pc
    memory := fun i => if i = 11 then scratch else if i = 9 then a else
      if i = 10 then b else frame.memory i
    outputRev := bytes.reverse ++ frame.outputRev
    elapsed := frame.elapsed + cost
    halted := false }

def fixedGateInstructions : Program :=
  [.literal 11 0, .writeOutput 11, .writeOutput 11, .writeOutput 9]

def notGateInstructions : Program :=
  [.literal 11 0, .writeOutput 11, .literal 11 1, .writeOutput 11, .writeNatOutput 9]

def andGateInstructions : Program :=
  [.literal 11 1, .writeOutput 11, .literal 11 0, .writeOutput 11,
    .writeNatOutput 9, .writeNatOutput 10]

def notGateEmitCost (a : ℕ) : ℕ := 54 + 2 * a.bits.length + wordLength a

def andGateEmitCost (a b : ℕ) : ℕ :=
  66 + 2 * a.bits.length + 2 * b.bits.length + wordLength a + wordLength b

/-- The four actual instructions emit exactly the constant record, including zero-input gates. -/
theorem machineSteps_fixedGate (tail : Program) (oracle : Oracle) (frame : MachineState)
    (value : Bool) :
    machineSteps (fixedGateInstructions ++ tail) oracle 4
      (gateRecordInputState frame value.toNat (frame.memory 10)) =
      some (gateRecordOutputState frame value.toNat (frame.memory 10) 4 0 42
        (fixedGateBytes value)) := by
  cases value <;>
    simp [machineSteps, machineStep, fixedGateInstructions, gateRecordInputState,
      gateRecordOutputState, MachineState.write, instructionCost, Instruction.immediates,
      fixedGateBytes, wordLength]

/-- The five actual instructions emit tag 01 and the canonical input index. -/
theorem machineSteps_notGate (tail : Program) (oracle : Oracle) (frame : MachineState)
    (a : ℕ) :
    machineSteps (notGateInstructions ++ tail) oracle 5
      (gateRecordInputState frame a (frame.memory 10)) =
      some (gateRecordOutputState frame a (frame.memory 10) 5 1 (notGateEmitCost a)
        (notGateBytes a)) := by
  simp [machineSteps, machineStep, notGateInstructions, gateRecordInputState,
    gateRecordOutputState, MachineState.write, instructionCost, Instruction.immediates,
    notGateEmitCost, notGateBytes, wordLength, List.append_assoc]
  constructor
  · funext i
    by_cases hi : i = 11 <;> simp [hi]
  · omega

/-- The six actual instructions emit tag 10 and both canonical indices in frozen order. -/
theorem machineSteps_andGate (tail : Program) (oracle : Oracle) (frame : MachineState)
    (a b : ℕ) :
    machineSteps (andGateInstructions ++ tail) oracle 6 (gateRecordInputState frame a b) =
      some (gateRecordOutputState frame a b 6 0 (andGateEmitCost a b) (andGateBytes a b)) := by
  simp [machineSteps, machineStep, andGateInstructions, gateRecordInputState,
    gateRecordOutputState, MachineState.write, instructionCost, Instruction.immediates,
    andGateEmitCost, andGateBytes, wordLength, List.reverse_append, List.append_assoc]
  constructor
  · funext i
    by_cases hi : i = 11 <;> simp [hi]
  · omega

theorem notGateEmitCost_le (a N : ℕ) (ha : a ≤ N) :
    notGateEmitCost a ≤ 57 * wordLength N := by
  have hb := bits_length_le_wordLength_of_le ha
  have hw := wordLength_mono ha
  have hp := wordLength_pos N
  unfold notGateEmitCost
  omega

theorem andGateEmitCost_le (a b N : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    andGateEmitCost a b ≤ 72 * wordLength N := by
  have hab := bits_length_le_wordLength_of_le ha
  have hbb := bits_length_le_wordLength_of_le hb
  have haw := wordLength_mono ha
  have hbw := wordLength_mono hb
  have hp := wordLength_pos N
  unfold andGateEmitCost
  omega

/-- These are nonhalting emitters preserving the query, oracle history and all input streams. -/
theorem gateRecordOutputState_frame (frame : MachineState) (a b pc scratch cost : ℕ)
    (bytes : List Bool) :
    (gateRecordOutputState frame a b pc scratch cost bytes).pc = pc ∧
    (gateRecordOutputState frame a b pc scratch cost bytes).halted = false ∧
    (gateRecordOutputState frame a b pc scratch cost bytes).input = frame.input ∧
    (gateRecordOutputState frame a b pc scratch cost bytes).answer = frame.answer ∧
    (gateRecordOutputState frame a b pc scratch cost bytes).queryRev = frame.queryRev ∧
    (gateRecordOutputState frame a b pc scratch cost bytes).queries = frame.queries ∧
    (gateRecordOutputState frame a b pc scratch cost bytes).outputBits = frame.outputBits ++ bytes ∧
    (gateRecordOutputState frame a b pc scratch cost bytes).elapsed = frame.elapsed + cost ∧
    (∀ i, i ≠ 11 → (gateRecordOutputState frame a b pc scratch cost bytes).memory i =
      (gateRecordInputState frame a b).memory i) := by
  simp only [gateRecordOutputState, gateRecordInputState, MachineState.outputBits,
    MachineState.queries, List.reverse_append, List.reverse_reverse, true_and]
  intro i hi
  simp only [hi, ↓reduceIte]

/-- Full exact finite-gate encoding and actual bit cost, with no input index for the constant gate. -/
theorem machineSteps_fixedGate_spec (tail : Program) (oracle : Oracle) (frame : MachineState)
    (n : ℕ) (value : Bool) :
    ∃ t : MachineState,
      machineSteps (fixedGateInstructions ++ tail) oracle 4
        (gateRecordInputState frame value.toNat (frame.memory 10)) = some t ∧
      t.outputBits = frame.outputBits ++ (Gate.fixed value : Gate n).encode ∧
      t.elapsed ≤ frame.elapsed + 42 * wordLength n := by
  refine ⟨gateRecordOutputState frame value.toNat (frame.memory 10) 4 0 42
    (fixedGateBytes value), machineSteps_fixedGate tail oracle frame value, ?_, ?_⟩
  · simp [gateRecordOutputState, MachineState.outputBits, fixedGateBytes, Gate.encode]
  · have hp := wordLength_pos n
    change frame.elapsed + 42 ≤ frame.elapsed + 42 * wordLength n
    omega

theorem machineSteps_notGate_spec (tail : Program) (oracle : Oracle) (frame : MachineState)
    {n : ℕ} (a : Fin n) :
    ∃ t : MachineState,
      machineSteps (notGateInstructions ++ tail) oracle 5
        (gateRecordInputState frame a.val (frame.memory 10)) = some t ∧
      t.outputBits = frame.outputBits ++ (Gate.not a).encode ∧
      t.elapsed ≤ frame.elapsed + 57 * wordLength n := by
  refine ⟨gateRecordOutputState frame a.val (frame.memory 10) 5 1 (notGateEmitCost a.val)
    (notGateBytes a.val), machineSteps_notGate tail oracle frame a.val, ?_, ?_⟩
  · simp [gateRecordOutputState, MachineState.outputBits, notGateBytes, Gate.encode]
  · exact Nat.add_le_add_left (notGateEmitCost_le a.val n (Nat.le_of_lt a.isLt)) frame.elapsed

theorem machineSteps_andGate_spec (tail : Program) (oracle : Oracle) (frame : MachineState)
    {n : ℕ} (a b : Fin n) :
    ∃ t : MachineState,
      machineSteps (andGateInstructions ++ tail) oracle 6
        (gateRecordInputState frame a.val b.val) = some t ∧
      t.outputBits = frame.outputBits ++ (Gate.and a b).encode ∧
      t.elapsed ≤ frame.elapsed + 72 * wordLength n := by
  refine ⟨gateRecordOutputState frame a.val b.val 6 0 (andGateEmitCost a.val b.val)
    (andGateBytes a.val b.val), machineSteps_andGate tail oracle frame a.val b.val, ?_, ?_⟩
  · simp [gateRecordOutputState, MachineState.outputBits, andGateBytes, Gate.encode, List.append_assoc]
  · exact Nat.add_le_add_left
      (andGateEmitCost_le a.val b.val n (Nat.le_of_lt a.isLt) (Nat.le_of_lt b.isLt)) frame.elapsed

end Autoformalization.ReLUQuadrature
