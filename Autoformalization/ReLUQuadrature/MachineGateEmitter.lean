module

public import Autoformalization.ReLUQuadrature.MachineLoops
public import Autoformalization.ReLUQuadrature.EncodingSize
public import Autoformalization.ReLUQuadrature.GateEncoding

/-! A literal machine block emitting the actual three-clause AND equivalence. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- The three clause records, without the enclosing CNF variable/count headers. -/
def andClauseBytes (z a b : ℕ) : List Bool :=
  encodeNat 2 ++ encodeNat z ++ [false] ++ encodeNat a ++ [true] ++
  encodeNat 2 ++ encodeNat z ++ [false] ++ encodeNat b ++ [true] ++
  encodeNat 3 ++ encodeNat z ++ [true] ++ encodeNat a ++ [false] ++ encodeNat b ++ [false]

/-- The byte order and polarities are exactly those of the actual gate CNF. -/
theorem andClauseBytes_eq_toCNF {n : ℕ} (a b : Fin n) :
    andClauseBytes n a.val b.val =
      (Gate.and a b).toCNF.clauses.toList.flatMap (fun clause =>
        encodeList (fun literal : Fin (n + 1) × Bool => encodeNat literal.1.val ++ [literal.2])
          clause.literals) := by
  simp [andClauseBytes, Gate.toCNF, Std.Sat.CNF.add, Std.Sat.CNF.empty,
    Std.Sat.CNF.Clause.literals_add, Std.Sat.CNF.Clause.literals_empty,
    encodeList, List.append_assoc]

/-- Adding the two enclosing headers recovers the exact full one-gate counting encoding. -/
theorem andClauseBytes_full_encoding {n : ℕ} (a b : Fin n) :
    (Gate.and a b).toCountingCNF.encode =
      encodeNat (n + 1) ++ encodeNat 3 ++ andClauseBytes n a.val b.val := by
  rw [andClauseBytes_eq_toCNF]
  simp [Gate.toCountingCNF, CountingCNF.encode, encodeList, Gate.toCNF,
    Std.Sat.CNF.add, Std.Sat.CNF.empty, List.append_assoc]

/-- Registers 8,9,10 hold output/left/right indices; only scratch register 11 is modified. -/
def andClauseInstructions : Program :=
  [.literal 11 2, .writeNatQuery 11, .writeNatQuery 8, .literal 11 0, .writeQuery 11,
    .writeNatQuery 9, .literal 11 1, .writeQuery 11,
    .literal 11 2, .writeNatQuery 11, .writeNatQuery 8, .literal 11 0, .writeQuery 11,
    .writeNatQuery 10, .literal 11 1, .writeQuery 11,
    .literal 11 3, .writeNatQuery 11, .writeNatQuery 8, .literal 11 1, .writeQuery 11,
    .writeNatQuery 9, .literal 11 0, .writeQuery 11, .writeNatQuery 10, .writeQuery 11]

/-- Exact sum of instruction, addressing, polarity and canonical-word transfer costs. -/
def andClauseEmitCost (z a b : ℕ) : ℕ :=
  400 + 6 * z.bits.length + 4 * a.bits.length + 4 * b.bits.length +
    3 * wordLength z + 2 * wordLength a + 2 * wordLength b

def andClauseInputState (frame : MachineState) (z a b : ℕ) : MachineState :=
  { frame with
    pc := 0
    memory := fun i => if i = 8 then z else if i = 9 then a else if i = 10 then b else frame.memory i
    halted := false }

/-- A two-literal clause record used for the two forward AND implications. -/
def andBinaryClauseBytes (z a : ℕ) : List Bool :=
  encodeNat 2 ++ encodeNat z ++ [false] ++ encodeNat a ++ [true]

/-- Intermediate frame with a specified scratch value and already emitted clause bytes. -/
def andClauseWorkState (frame : MachineState) (z a b pc scratch cost : ℕ)
    (bytes : List Bool) : MachineState :=
  { frame with
    pc := pc
    memory := fun i => if i = 11 then scratch else if i = 8 then z else if i = 9 then a else
      if i = 10 then b else frame.memory i
    queryRev := bytes.reverse ++ frame.queryRev
    elapsed := frame.elapsed + cost
    halted := false }

def andClauseOutputState (frame : MachineState) (z a b : ℕ) : MachineState :=
  andClauseWorkState frame z a b 26 0 (andClauseEmitCost z a b) (andClauseBytes z a b)

def andClauseFirstCost (z a : ℕ) : ℕ :=
  100 + 2 * z.bits.length + 2 * a.bits.length + wordLength z + wordLength a

def andClauseSecondCost (z b : ℕ) : ℕ :=
  126 + 2 * z.bits.length + 2 * b.bits.length + wordLength z + wordLength b

/-- The first eight real instructions emit exactly the first forward clause. -/
theorem machineSteps_andClauses_first (tail : Program) (oracle : Oracle) (frame : MachineState)
    (z a b : ℕ) :
    machineSteps (andClauseInstructions ++ tail) oracle 8 (andClauseInputState frame z a b) =
      some (andClauseWorkState frame z a b 8 1 (andClauseFirstCost z a) (andBinaryClauseBytes z a)) := by
  simp only [machineSteps, machineStep, andClauseInputState, Bool.false_eq_true, ↓reduceIte,
    andClauseInstructions, List.cons_append, List.nil_append, List.length_cons, lt_add_iff_pos_left, add_pos_iff,
    Nat.ofNat_pos, or_true, getElem?_pos, List.getElem_cons_zero, MachineState.write, zero_add, instructionCost,
    wordLength, Nat.log2_zero, Nat.reduceAdd, Nat.reduceLog2, Instruction.immediates, machineWordCode_eq_encodeNat,
    encodeNat_length, Nat.land_eq, Nat.lor_eq, Nat.xor_eq, mul_ite, Option.bind_eq_bind, Option.bind_some,
    List.map_cons, Nat.log2_two, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Option.bind_fun_some,
    List.getElem_cons_succ, Nat.reduceMul, List.length_append, List.length_reverse, List.reverse_append,
    List.reverse_reverse, Nat.reduceEqDiff, List.append_assoc, mul_zero, ite_eq_left_iff, Nat.zero_mod, Nat.reduceBEq,
    List.reverse_cons, Nat.succ_ne_self, mul_one, Nat.mod_succ, BEq.rfl, andClauseWorkState, andBinaryClauseBytes,
    List.reverse_nil, andClauseFirstCost, Option.some.injEq, MachineState.mk.injEq, and_true, true_and]
  constructor
  · funext i
    by_cases hi : i = 11 <;> simp [hi]
  · have htwo : (Nat.bits 2).length = 2 := by decide
    omega

/-- The next eight real instructions emit the second forward clause. -/
theorem machineSteps_andClauses_second (tail : Program) (oracle : Oracle) (frame : MachineState)
    (z a b : ℕ) :
    machineSteps (andClauseInstructions ++ tail) oracle 8
      (andClauseWorkState frame z a b 8 1 (andClauseFirstCost z a) (andBinaryClauseBytes z a)) =
      some (andClauseWorkState frame z a b 16 1 (andClauseFirstCost z a + andClauseSecondCost z b)
        (andBinaryClauseBytes z a ++ andBinaryClauseBytes z b)) := by
  simp only [machineSteps, machineStep, andClauseWorkState, andBinaryClauseBytes, List.append_assoc,
    List.cons_append, List.nil_append, List.reverse_append, List.reverse_cons, List.reverse_nil, andClauseFirstCost,
    wordLength, Bool.false_eq_true, ↓reduceIte, andClauseInstructions, List.length_cons, lt_add_iff_pos_left,
    add_pos_iff, Nat.ofNat_pos, or_true, getElem?_pos, List.getElem_cons_succ, List.getElem_cons_zero,
    MachineState.write, Nat.reduceAdd, instructionCost, Nat.reduceLog2, Instruction.immediates,
    machineWordCode_eq_encodeNat, encodeNat_length, List.length_append, List.length_reverse, List.reverse_reverse,
    Nat.land_eq, Nat.lor_eq, Nat.xor_eq, mul_ite, mul_one, Option.bind_eq_bind, Option.bind_some, List.map_cons,
    Nat.log2_two, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Option.bind_fun_some, Nat.reduceMul,
    Nat.reduceEqDiff, Nat.log2_zero, zero_add, mul_zero, ite_eq_left_iff, Nat.zero_mod, Nat.reduceBEq, Nat.succ_ne_self,
    Nat.mod_succ, BEq.rfl, andClauseSecondCost, Option.some.injEq, MachineState.mk.injEq, and_true, true_and]
  constructor
  · funext i
    by_cases hi : i = 11 <;> simp [hi]
  · have htwo : (Nat.bits 2).length = 2 := by decide
    omega

def andClauseThirdPrefixBytes (z a b : ℕ) : List Bool :=
  andBinaryClauseBytes z a ++ andBinaryClauseBytes z b ++ encodeNat 3 ++ encodeNat z ++ [true]

def andClauseThirdHeadCost (z : ℕ) : ℕ := 91 + 2 * z.bits.length + wordLength z

/-- Start the reverse implication by emitting its width and positive output literal. -/
theorem machineSteps_andClauses_third_head (tail : Program) (oracle : Oracle) (frame : MachineState)
    (z a b : ℕ) :
    machineSteps (andClauseInstructions ++ tail) oracle 5
      (andClauseWorkState frame z a b 16 1 (andClauseFirstCost z a + andClauseSecondCost z b)
        (andBinaryClauseBytes z a ++ andBinaryClauseBytes z b)) =
      some (andClauseWorkState frame z a b 21 1
        (andClauseFirstCost z a + andClauseSecondCost z b + andClauseThirdHeadCost z)
        (andClauseThirdPrefixBytes z a b)) := by
  simp only [machineSteps, machineStep, andClauseWorkState, andBinaryClauseBytes, List.append_assoc,
    List.cons_append, List.nil_append, List.reverse_append, List.reverse_cons, List.reverse_nil, andClauseFirstCost,
    wordLength, andClauseSecondCost, Bool.false_eq_true, ↓reduceIte, andClauseInstructions, List.length_cons,
    lt_add_iff_pos_left, add_pos_iff, Nat.ofNat_pos, or_true, getElem?_pos, List.getElem_cons_succ,
    List.getElem_cons_zero, MachineState.write, Nat.reduceAdd, instructionCost, Nat.reduceLog2, Instruction.immediates,
    machineWordCode_eq_encodeNat, encodeNat_length, List.length_append, List.length_reverse, List.reverse_reverse,
    Nat.land_eq, Nat.lor_eq, Nat.xor_eq, mul_ite, mul_one, Option.bind_eq_bind, Option.bind_some, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, Option.bind_fun_some, Nat.reduceMul, Nat.reduceEqDiff,
    zero_add, Nat.mod_succ, BEq.rfl, andClauseThirdPrefixBytes, andClauseThirdHeadCost, Option.some.injEq,
    MachineState.mk.injEq, and_true, true_and]
  constructor
  · funext i
    by_cases hi : i = 11 <;> simp [hi]
  · have hthree : (Nat.bits 3).length = 2 := by decide
    omega

/-- Finish the reverse implication with both negative input literals. -/
theorem machineSteps_andClauses_third_tail (tail : Program) (oracle : Oracle) (frame : MachineState)
    (z a b : ℕ) :
    machineSteps (andClauseInstructions ++ tail) oracle 5
      (andClauseWorkState frame z a b 21 1
        (andClauseFirstCost z a + andClauseSecondCost z b + andClauseThirdHeadCost z)
        (andClauseThirdPrefixBytes z a b)) =
      some (andClauseOutputState frame z a b) := by
  simp only [machineSteps, machineStep, andClauseWorkState, andClauseThirdPrefixBytes, andBinaryClauseBytes,
    List.append_assoc, List.cons_append, List.nil_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
    andClauseFirstCost, wordLength, andClauseSecondCost, andClauseThirdHeadCost, Bool.false_eq_true, ↓reduceIte,
    andClauseInstructions, List.length_cons, lt_add_iff_pos_left, add_pos_iff, Nat.ofNat_pos, or_true, getElem?_pos,
    List.getElem_cons_succ, List.getElem_cons_zero, MachineState.write, Nat.reduceAdd, instructionCost, Nat.reduceLog2,
    Instruction.immediates, machineWordCode_eq_encodeNat, encodeNat_length, List.length_append, List.length_reverse,
    List.reverse_reverse, Nat.land_eq, Nat.lor_eq, Nat.xor_eq, mul_ite, mul_one, Option.bind_eq_bind, Option.bind_some,
    Nat.reduceEqDiff, Nat.succ_ne_self, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Option.bind_fun_some, Nat.log2_zero, zero_add, mul_zero, ite_eq_left_iff, Nat.zero_mod, Nat.reduceBEq,
    Order.lt_two_iff, zero_le, Order.lt_add_one_iff, andClauseOutputState, andClauseBytes, andClauseEmitCost,
    Option.some.injEq, MachineState.mk.injEq, and_true, true_and]
  constructor
  · funext i
    by_cases hi : i = 11 <;> simp [hi]
  · omega

/-- The final ten real instructions emit the reverse AND implication. -/
theorem machineSteps_andClauses_third (tail : Program) (oracle : Oracle) (frame : MachineState)
    (z a b : ℕ) :
    machineSteps (andClauseInstructions ++ tail) oracle 10
      (andClauseWorkState frame z a b 16 1 (andClauseFirstCost z a + andClauseSecondCost z b)
        (andBinaryClauseBytes z a ++ andBinaryClauseBytes z b)) =
      some (andClauseOutputState frame z a b) := by
  change machineSteps (andClauseInstructions ++ tail) oracle (5 + 5) _ = _
  rw [machineSteps_add, machineSteps_andClauses_third_head, Option.bind_some,
    machineSteps_andClauses_third_tail]

/-- All twenty-six actual instructions execute without inspecting the oracle or surrounding frame. -/
theorem machineSteps_andClauses (tail : Program) (oracle : Oracle) (frame : MachineState)
    (z a b : ℕ) :
    machineSteps (andClauseInstructions ++ tail) oracle 26 (andClauseInputState frame z a b) =
      some (andClauseOutputState frame z a b) := by
  change machineSteps (andClauseInstructions ++ tail) oracle (8 + (8 + 10)) _ = _
  rw [machineSteps_add, machineSteps_andClauses_first, Option.bind_some,
    machineSteps_add, machineSteps_andClauses_second, Option.bind_some, machineSteps_andClauses_third]

theorem andClauseEmitCost_le (z a b N : ℕ) (hz : z ≤ N) (ha : a ≤ N) (hb : b ≤ N) :
    andClauseEmitCost z a b ≤ 421 * wordLength N := by
  have hzbits := bits_length_le_wordLength_of_le hz
  have habits := bits_length_le_wordLength_of_le ha
  have hbbits := bits_length_le_wordLength_of_le hb
  have hzword := wordLength_mono hz
  have haword := wordLength_mono ha
  have hbword := wordLength_mono hb
  have hpos := wordLength_pos N
  unfold andClauseEmitCost
  omega

/-- The block preserves input, answer, output and oracle-call history, and only clobbers scratch 11. -/
theorem andClauseOutputState_frame (frame : MachineState) (z a b : ℕ) :
    (andClauseOutputState frame z a b).pc = 26 ∧
    (andClauseOutputState frame z a b).halted = false ∧
    (andClauseOutputState frame z a b).input = frame.input ∧
    (andClauseOutputState frame z a b).answer = frame.answer ∧
    (andClauseOutputState frame z a b).outputBits = frame.outputBits ∧
    (andClauseOutputState frame z a b).queries = frame.queries ∧
    (andClauseOutputState frame z a b).queryRev.reverse =
      frame.queryRev.reverse ++ andClauseBytes z a b ∧
    (∀ i, i ≠ 11 → (andClauseOutputState frame z a b).memory i =
      (andClauseInputState frame z a b).memory i) := by
  simp only [andClauseOutputState, andClauseWorkState, andClauseInputState,
    MachineState.outputBits, MachineState.queries, List.reverse_append, List.reverse_reverse,
    true_and]
  intro i hi
  simp only [hi, ↓reduceIte]

/-- The cost bound concerns the actual successful instruction run and its exact preserved frame. -/
theorem machineSteps_andClauses_spec (tail : Program) (oracle : Oracle) (frame : MachineState)
    (z a b N : ℕ) (hz : z ≤ N) (ha : a ≤ N) (hb : b ≤ N) :
    ∃ t : MachineState,
      machineSteps (andClauseInstructions ++ tail) oracle 26 (andClauseInputState frame z a b) = some t ∧
      t.pc = 26 ∧ t.halted = false ∧ t.input = frame.input ∧ t.answer = frame.answer ∧
      t.outputBits = frame.outputBits ∧ t.queries = frame.queries ∧
      t.queryRev.reverse = frame.queryRev.reverse ++ andClauseBytes z a b ∧
      (∀ i, i ≠ 11 → t.memory i = (andClauseInputState frame z a b).memory i) ∧
      t.elapsed ≤ frame.elapsed + 421 * wordLength N := by
  have hf := andClauseOutputState_frame frame z a b
  refine ⟨andClauseOutputState frame z a b, machineSteps_andClauses tail oracle frame z a b,
    hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2, ?_⟩
  exact Nat.add_le_add_left (andClauseEmitCost_le z a b N hz ha hb) frame.elapsed

end Autoformalization.ReLUQuadrature
