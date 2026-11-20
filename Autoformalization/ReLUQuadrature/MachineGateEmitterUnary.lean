module

public import Autoformalization.ReLUQuadrature.MachineGateEmitter

/-! Literal framed machine blocks for the unit and NOT clauses of actual gates. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- One constant-gate clause, omitting the enclosing CNF headers. -/
def fixedClauseBytes (z : ℕ) (value : Bool) : List Bool :=
  encodeNat 1 ++ encodeNat z ++ [value]

/-- The two NOT equivalence clauses, in the frozen encoder's literal order. -/
def notClauseBytes (z a : ℕ) : List Bool :=
  encodeNat 2 ++ encodeNat z ++ [true] ++ encodeNat a ++ [true] ++
  encodeNat 2 ++ encodeNat z ++ [false] ++ encodeNat a ++ [false]

theorem fixedClauseBytes_full_encoding (n : ℕ) (value : Bool) :
    (Gate.fixed value : Gate n).toCountingCNF.encode =
      encodeNat (n + 1) ++ encodeNat 1 ++ fixedClauseBytes n value := by
  simp [Gate.toCountingCNF, CountingCNF.encode, encodeList, Gate.toCNF,
    Std.Sat.CNF.add, Std.Sat.CNF.empty, Std.Sat.CNF.Clause.literals_add,
    Std.Sat.CNF.Clause.literals_empty, fixedClauseBytes, List.append_assoc]

theorem notClauseBytes_full_encoding {n : ℕ} (a : Fin n) :
    (Gate.not a).toCountingCNF.encode =
      encodeNat (n + 1) ++ encodeNat 2 ++ notClauseBytes n a.val := by
  simp [Gate.toCountingCNF, CountingCNF.encode, encodeList, Gate.toCNF,
    Std.Sat.CNF.add, Std.Sat.CNF.empty, Std.Sat.CNF.Clause.literals_add,
    Std.Sat.CNF.Clause.literals_empty, notClauseBytes, List.append_assoc]

/-- Input registers 8,9 contain the output index and either an input index or a polarity. -/
def unaryClauseInputState (frame : MachineState) (z a : ℕ) : MachineState :=
  andClauseInputState frame z a (frame.memory 10)

/-- Preserve all memory outside scratch 11 and the explicitly initialized input registers. -/
def unaryClauseWorkState (frame : MachineState) (z a pc scratch cost : ℕ)
    (bytes : List Bool) : MachineState :=
  andClauseWorkState frame z a (frame.memory 10) pc scratch cost bytes

def fixedClauseInstructions : Program :=
  [.literal 11 1, .writeNatQuery 11, .writeNatQuery 8, .writeQuery 9]

def fixedClauseEmitCost (z : ℕ) : ℕ := 43 + 2 * z.bits.length + wordLength z

def fixedClauseOutputState (frame : MachineState) (z : ℕ) (value : Bool) : MachineState :=
  unaryClauseWorkState frame z value.toNat 4 1 (fixedClauseEmitCost z) (fixedClauseBytes z value)

/-- Four actual instructions emit the unit clause, including the zero-input gate case. -/
theorem machineSteps_fixedClause (tail : Program) (oracle : Oracle) (frame : MachineState)
    (z : ℕ) (value : Bool) :
    machineSteps (fixedClauseInstructions ++ tail) oracle 4
      (unaryClauseInputState frame z value.toNat) = some (fixedClauseOutputState frame z value) := by
  cases value <;>
    simp [machineSteps, machineStep, fixedClauseInstructions, unaryClauseInputState,
      unaryClauseWorkState, andClauseInputState, andClauseWorkState, fixedClauseOutputState,
      MachineState.write, instructionCost, Instruction.immediates, fixedClauseEmitCost,
      fixedClauseBytes, wordLength, List.reverse_append, List.append_assoc] <;>
    omega

def notClauseInstructions : Program :=
  [.literal 11 2, .writeNatQuery 11, .writeNatQuery 8, .literal 11 1, .writeQuery 11,
    .writeNatQuery 9, .writeQuery 11,
    .literal 11 2, .writeNatQuery 11, .writeNatQuery 8, .literal 11 0, .writeQuery 11,
    .writeNatQuery 9, .writeQuery 11]

def notClauseFirstBytes (z a : ℕ) : List Bool :=
  encodeNat 2 ++ encodeNat z ++ [true] ++ encodeNat a ++ [true]

def notClauseFirstCost (z a : ℕ) : ℕ :=
  86 + 2 * z.bits.length + 2 * a.bits.length + wordLength z + wordLength a

def notClauseEmitCost (z a : ℕ) : ℕ :=
  195 + 4 * z.bits.length + 4 * a.bits.length + 2 * wordLength z + 2 * wordLength a

def notClauseOutputState (frame : MachineState) (z a : ℕ) : MachineState :=
  unaryClauseWorkState frame z a 14 0 (notClauseEmitCost z a) (notClauseBytes z a)

theorem machineSteps_notClauses_first (tail : Program) (oracle : Oracle) (frame : MachineState)
    (z a : ℕ) :
    machineSteps (notClauseInstructions ++ tail) oracle 7 (unaryClauseInputState frame z a) =
      some (unaryClauseWorkState frame z a 7 1 (notClauseFirstCost z a) (notClauseFirstBytes z a)) := by
  simp [machineSteps, machineStep, notClauseInstructions, unaryClauseInputState,
    unaryClauseWorkState, andClauseInputState, andClauseWorkState,
    MachineState.write, instructionCost, Instruction.immediates, notClauseFirstCost,
    notClauseFirstBytes, wordLength, List.reverse_append, List.append_assoc]
  constructor
  · funext i
    by_cases hi : i = 11 <;> simp [hi]
  · have htwo : (Nat.bits 2).length = 2 := by decide
    omega

theorem machineSteps_notClauses_second (tail : Program) (oracle : Oracle) (frame : MachineState)
    (z a : ℕ) :
    machineSteps (notClauseInstructions ++ tail) oracle 7
      (unaryClauseWorkState frame z a 7 1 (notClauseFirstCost z a) (notClauseFirstBytes z a)) =
      some (notClauseOutputState frame z a) := by
  simp [machineSteps, machineStep, notClauseInstructions, unaryClauseWorkState,
    andClauseWorkState, notClauseOutputState, MachineState.write, instructionCost,
    Instruction.immediates, notClauseFirstCost, notClauseFirstBytes, notClauseEmitCost,
    notClauseBytes, wordLength, List.reverse_append, List.append_assoc]
  constructor
  · funext i
    by_cases hi : i = 11 <;> simp [hi]
  · have htwo : (Nat.bits 2).length = 2 := by decide
    omega

/-- Fourteen actual instructions emit both NOT clauses and stop before the arbitrary tail. -/
theorem machineSteps_notClauses (tail : Program) (oracle : Oracle) (frame : MachineState)
    (z a : ℕ) :
    machineSteps (notClauseInstructions ++ tail) oracle 14 (unaryClauseInputState frame z a) =
      some (notClauseOutputState frame z a) := by
  change machineSteps (notClauseInstructions ++ tail) oracle (7 + 7) _ = _
  rw [machineSteps_add, machineSteps_notClauses_first, Option.bind_some,
    machineSteps_notClauses_second]

theorem fixedClauseEmitCost_le (z N : ℕ) (hz : z ≤ N) :
    fixedClauseEmitCost z ≤ 46 * wordLength N := by
  have hb := bits_length_le_wordLength_of_le hz
  have hw := wordLength_mono hz
  have hp := wordLength_pos N
  unfold fixedClauseEmitCost
  omega

theorem notClauseEmitCost_le (z a N : ℕ) (hz : z ≤ N) (ha : a ≤ N) :
    notClauseEmitCost z a ≤ 207 * wordLength N := by
  have hzbits := bits_length_le_wordLength_of_le hz
  have habits := bits_length_le_wordLength_of_le ha
  have hzword := wordLength_mono hz
  have haword := wordLength_mono ha
  have hp := wordLength_pos N
  unfold notClauseEmitCost
  omega

/-- Generic frame identity for both unary emitters, including preservation of register 10. -/
theorem unaryClauseWorkState_frame (frame : MachineState) (z a pc scratch cost : ℕ)
    (bytes : List Bool) :
    (unaryClauseWorkState frame z a pc scratch cost bytes).pc = pc ∧
    (unaryClauseWorkState frame z a pc scratch cost bytes).halted = false ∧
    (unaryClauseWorkState frame z a pc scratch cost bytes).input = frame.input ∧
    (unaryClauseWorkState frame z a pc scratch cost bytes).answer = frame.answer ∧
    (unaryClauseWorkState frame z a pc scratch cost bytes).outputBits = frame.outputBits ∧
    (unaryClauseWorkState frame z a pc scratch cost bytes).queries = frame.queries ∧
    (unaryClauseWorkState frame z a pc scratch cost bytes).queryRev.reverse =
      frame.queryRev.reverse ++ bytes ∧
    (∀ i, i ≠ 11 → (unaryClauseWorkState frame z a pc scratch cost bytes).memory i =
      (unaryClauseInputState frame z a).memory i) ∧
    (unaryClauseWorkState frame z a pc scratch cost bytes).memory 10 = frame.memory 10 := by
  simp only [unaryClauseWorkState, unaryClauseInputState, andClauseWorkState, andClauseInputState,
    MachineState.outputBits, MachineState.queries, List.reverse_append, List.reverse_reverse,
    true_and]
  constructor
  · intro i hi
    simp only [hi, ↓reduceIte]
  · rfl

/-- Exact fixed-gate execution with a logarithmic addressing and encoding cost bound. -/
theorem machineSteps_fixedClause_spec (tail : Program) (oracle : Oracle) (frame : MachineState)
    (z N : ℕ) (value : Bool) (hz : z ≤ N) :
    ∃ t : MachineState,
      machineSteps (fixedClauseInstructions ++ tail) oracle 4
        (unaryClauseInputState frame z value.toNat) = some t ∧
      t.pc = 4 ∧ t.halted = false ∧ t.input = frame.input ∧ t.answer = frame.answer ∧
      t.outputBits = frame.outputBits ∧ t.queries = frame.queries ∧
      t.queryRev.reverse = frame.queryRev.reverse ++ fixedClauseBytes z value ∧
      (∀ i, i ≠ 11 → t.memory i = (unaryClauseInputState frame z value.toNat).memory i) ∧
      t.elapsed ≤ frame.elapsed + 46 * wordLength N := by
  have hf := unaryClauseWorkState_frame frame z value.toNat 4 1
    (fixedClauseEmitCost z) (fixedClauseBytes z value)
  refine ⟨fixedClauseOutputState frame z value, machineSteps_fixedClause tail oracle frame z value,
    hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, ?_⟩
  exact Nat.add_le_add_left (fixedClauseEmitCost_le z N hz) frame.elapsed

/-- Exact NOT-gate execution with the same arbitrary surrounding frame and continuation. -/
theorem machineSteps_notClauses_spec (tail : Program) (oracle : Oracle) (frame : MachineState)
    (z a N : ℕ) (hz : z ≤ N) (ha : a ≤ N) :
    ∃ t : MachineState,
      machineSteps (notClauseInstructions ++ tail) oracle 14 (unaryClauseInputState frame z a) = some t ∧
      t.pc = 14 ∧ t.halted = false ∧ t.input = frame.input ∧ t.answer = frame.answer ∧
      t.outputBits = frame.outputBits ∧ t.queries = frame.queries ∧
      t.queryRev.reverse = frame.queryRev.reverse ++ notClauseBytes z a ∧
      (∀ i, i ≠ 11 → t.memory i = (unaryClauseInputState frame z a).memory i) ∧
      t.elapsed ≤ frame.elapsed + 207 * wordLength N := by
  have hf := unaryClauseWorkState_frame frame z a 14 0 (notClauseEmitCost z a) (notClauseBytes z a)
  refine ⟨notClauseOutputState frame z a, machineSteps_notClauses tail oracle frame z a,
    hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, ?_⟩
  exact Nat.add_le_add_left (notClauseEmitCost_le z a N hz ha) frame.elapsed

end Autoformalization.ReLUQuadrature
