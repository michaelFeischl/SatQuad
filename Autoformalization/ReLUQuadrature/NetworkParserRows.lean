module

public import Autoformalization.ReLUQuadrature.NetworkParserProgram
public import Autoformalization.ReLUQuadrature.MachineStoreIntegers
public import Autoformalization.ReLUQuadrature.MachineBlockExecution
public import Autoformalization.ReLUQuadrature.MachineMemory

import Init.Omega
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith

/-! Actual signed-row and bias parsing inside the fixed network parser program. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Both inlined signed-store blocks are literal relocations of the proved nine-instruction loop. -/
theorem networkParser_store_decomposition (offset : ℕ) (ho : offset = 18 ∨ offset = 30)
    (tail : Program) :
    networkParserPrefix ++ tail = networkParserPrefix.take offset ++
      relocateProgram offset storeIntegersPrefix ++ (networkParserPrefix.drop (offset + 9) ++ tail) := by
  rcases ho with rfl | rfl <;> rfl

/-- Real execution of either inlined signed store, including the actual relocation overhead. -/
theorem machineSteps_networkParser_store (offset : ℕ) (ho : offset = 18 ∨ offset = 30)
    (tail : Program) (oracle : Oracle) (frame : MachineState)
    (base : ℕ) (hb : 32 ≤ base) (xs : List ℤ) (sign magnitude : ℕ)
    (rest : List Bool) (elapsed : ℕ) :
    ∃ finalElapsed,
      machineSteps (networkParserPrefix ++ tail) oracle (9 * xs.length + 1)
        ((storeIntegersState frame xs.length base sign magnitude
          (xs.flatMap encodeInt ++ rest)).relocate offset elapsed) =
        some ((storeIntegersExitResult frame base xs sign magnitude rest).relocate offset finalElapsed) ∧
      finalElapsed ≤ elapsed + storeIntegersBodyCost base xs + 12 + 15 * (9 * xs.length + 1) := by
  have hlocal := machineSteps_storeIntegers_exit [] oracle frame base (by omega) xs sign magnitude rest
  simp only [List.append_nil] at hlocal
  have hpre : (networkParserPrefix.take offset).length = offset := by
    rcases ho with rfl | rfl <;> rfl
  obtain ⟨e, he, hc⟩ := machineSteps_relocate (networkParserPrefix.take offset) storeIntegersPrefix
    (networkParserPrefix.drop (offset + 9) ++ tail) offset hpre oracle _ _ _ hlocal elapsed
  refine ⟨e, ?_, ?_⟩
  · rw [networkParser_store_decomposition offset ho tail]
    exact he
  · have hw : wordLength offset = 5 := by rcases ho with rfl | rfl <;> rfl
    simp only [storeIntegersExitResult, storeIntegersIterResult, storeIntegersState, hw] at hc
    omega

/-- Enter a parser phase with explicitly supplied input and otherwise unchanged frame. -/
def parserPhaseEntry (frame : MachineState) (pc : ℕ) (input : List Bool) : MachineState :=
  { frame with pc := pc, input := input, halted := false }

/-- The literal row/bias length-read instruction, with arbitrary suffix and preserved metadata. -/
theorem machineSteps_networkParser_readList (pc : ℕ) (hp : pc = 17 ∨ pc = 29)
    (tail : Program) (oracle : Oracle) (frame : MachineState) (hone : frame.memory 8 = 1)
    (xs : List ℤ) (rest : List Bool) :
    machineSteps (networkParserPrefix ++ tail) oracle 1
      (parserPhaseEntry frame pc (encodeList encodeInt xs ++ rest)) =
      some ((storeIntegersState frame xs.length (frame.memory 5) (frame.memory 6) (frame.memory 7)
        (xs.flatMap encodeInt ++ rest)).relocate (pc + 1)
          (frame.elapsed + 15 + 2 * xs.length.bits.length + wordLength xs.length)) := by
  rcases hp with rfl | rfl <;>
    simp [machineSteps, machineStep, networkParserPrefix, parserPhaseEntry, encodeList,
      List.append_assoc, storeIntegersState, MachineState.relocate, MachineState.write,
      instructionCost, Instruction.immediates, machineReadCost, wordLength]
  all_goals
    constructor
    · funext a
      by_cases h4 : a = 4
      · simp [h4]
      by_cases h5 : a = 5
      · simp [h5]
      by_cases h6 : a = 6
      · simp [h6]
      by_cases h7 : a = 7
      · simp [h7]
      by_cases h8 : a = 8
      · simp [h8, hone]
      simp [h4, h5, h6, h7, h8]
    · omega

/-- Actual complete bias-list consumption, exiting at PC39 in the unchanged parser program. -/
theorem machineSteps_networkParser_bias (tail : Program) (oracle : Oracle)
    (frame : MachineState) (hone : frame.memory 8 = 1) (hbase : 32 ≤ frame.memory 5)
    (xs : List ℤ) (rest : List Bool) :
    ∃ elapsed,
      machineSteps (networkParserPrefix ++ tail) oracle (9 * xs.length + 2)
        (parserPhaseEntry frame 29 (encodeList encodeInt xs ++ rest)) =
        some ((storeIntegersExitResult frame (frame.memory 5) xs (frame.memory 6) (frame.memory 7) rest).relocate 30 elapsed) ∧
      elapsed ≤ frame.elapsed + 42 + 2 * xs.length.bits.length + wordLength xs.length +
        storeIntegersBodyCost (frame.memory 5) xs + 135 * xs.length := by
  obtain ⟨e, he, hc⟩ := machineSteps_networkParser_store 30 (Or.inr rfl) tail oracle frame
    (frame.memory 5) hbase xs (frame.memory 6) (frame.memory 7) rest
    (frame.elapsed + 15 + 2 * xs.length.bits.length + wordLength xs.length)
  refine ⟨e, ?_, ?_⟩
  · have hfuel : 9 * xs.length + 2 = 1 + (9 * xs.length + 1) := by omega
    rw [hfuel, machineSteps_add, machineSteps_networkParser_readList 29 (Or.inr rfl) tail oracle frame hone,
      Option.bind_some]
    exact he
  · omega

theorem machineSteps_networkParser_rowBranch (tail : Program) (oracle : Oracle)
    (frame : MachineState) (remaining : ℕ) (hcount : frame.memory 9 = remaining + 1)
    (input : List Bool) :
    machineSteps (networkParserPrefix ++ tail) oracle 1 (parserPhaseEntry frame 16 input) =
      some (parserPhaseEntry { frame with elapsed := frame.elapsed + 21 + wordLength (remaining + 1) }
        17 input) := by
  simp [machineSteps, machineStep, networkParserPrefix, parserPhaseEntry, hcount,
    instructionCost, Instruction.immediates, wordLength]
  omega

/-- Counter test and row length decoding are actual instructions16 and17. -/
theorem machineSteps_networkParser_rowRead (tail : Program) (oracle : Oracle)
    (frame : MachineState) (hone : frame.memory 8 = 1) (remaining : ℕ)
    (hcount : frame.memory 9 = remaining + 1) (xs : List ℤ) (rest : List Bool) :
    machineSteps (networkParserPrefix ++ tail) oracle 2
      (parserPhaseEntry frame 16 (encodeList encodeInt xs ++ rest)) =
      some ((storeIntegersState frame xs.length (frame.memory 5) (frame.memory 6) (frame.memory 7)
        (xs.flatMap encodeInt ++ rest)).relocate 18
          (frame.elapsed + 36 + wordLength (remaining + 1) +
            2 * xs.length.bits.length + wordLength xs.length)) := by
  rw [show 2 = 1 + 1 from rfl, machineSteps_add,
    machineSteps_networkParser_rowBranch tail oracle frame remaining hcount, Option.bind_some,
    machineSteps_networkParser_readList 17 (Or.inl rfl) tail oracle
      { frame with elapsed := frame.elapsed + 21 + wordLength (remaining + 1) } hone]
  simp only [storeIntegersState, MachineState.relocate]
  congr 2
  omega

/-- The row-loop advance changes only its control and row counter, charging both instructions. -/
def parserRowsAdvance (frame : MachineState) (remaining : ℕ) : MachineState :=
  { frame with
    pc := 16
    memory := fun a => if a = 9 then remaining else frame.memory a
    elapsed := frame.elapsed + 42 + wordLength (remaining + 1)
    halted := false }

theorem machineSteps_networkParser_rowAdvance (tail : Program) (oracle : Oracle)
    (frame : MachineState) (hone : frame.memory 8 = 1) (remaining : ℕ)
    (hcount : frame.memory 9 = remaining + 1) :
    machineSteps (networkParserPrefix ++ tail) oracle 2 (parserPhaseEntry frame 27 frame.input) =
      some (parserRowsAdvance frame remaining) := by
  simp [machineSteps, machineStep, networkParserPrefix, parserPhaseEntry, parserRowsAdvance,
    MachineState.write, hcount, hone, instructionCost, Instruction.immediates, wordLength]
  omega

/-- One complete actual row iteration, including its return to the row-loop head. -/
theorem machineSteps_networkParser_row (tail : Program) (oracle : Oracle)
    (frame : MachineState) (hone : frame.memory 8 = 1) (hbase : 32 ≤ frame.memory 5)
    (remaining : ℕ) (hcount : frame.memory 9 = remaining + 1)
    (xs : List ℤ) (rest : List Bool) :
    ∃ elapsed,
      machineSteps (networkParserPrefix ++ tail) oracle (9 * xs.length + 5)
        (parserPhaseEntry frame 16 (encodeList encodeInt xs ++ rest)) =
        some (parserRowsAdvance
          ((storeIntegersExitResult frame (frame.memory 5) xs (frame.memory 6) (frame.memory 7) rest).relocate 18 elapsed) remaining) ∧
      elapsed ≤ frame.elapsed + 63 + wordLength (remaining + 1) +
        2 * xs.length.bits.length + wordLength xs.length +
        storeIntegersBodyCost (frame.memory 5) xs + 135 * xs.length := by
  obtain ⟨e, he, hc⟩ := machineSteps_networkParser_store 18 (Or.inl rfl) tail oracle frame
    (frame.memory 5) hbase xs (frame.memory 6) (frame.memory 7) rest
    (frame.elapsed + 36 + wordLength (remaining + 1) +
      2 * xs.length.bits.length + wordLength xs.length)
  let mid := (storeIntegersExitResult frame (frame.memory 5) xs (frame.memory 6) (frame.memory 7) rest).relocate 18 e
  have hmidone : mid.memory 8 = 1 := by
    simp [mid, MachineState.relocate, storeIntegersExitResult, storeIntegersIterResult, storeIntegersState]
  have hmidcount : mid.memory 9 = remaining + 1 := by
    change (storeIntegersExitResult frame (frame.memory 5) xs (frame.memory 6) (frame.memory 7) rest).memory 9 = _
    rw [storeIntegersExitResult_outside frame _ xs _ _ rest 9 (Or.inr (by omega)) (Or.inl (by omega))]
    exact hcount
  have hmid : parserPhaseEntry mid 27 mid.input = mid := by
    simp [mid, parserPhaseEntry, MachineState.relocate, storeIntegersExitResult,
      storeIntegersIterResult, storeIntegersState]
  refine ⟨e, ?_, ?_⟩
  · have hfuel : 9 * xs.length + 5 = 2 + ((9 * xs.length + 1) + 2) := by omega
    rw [hfuel, machineSteps_add,
      machineSteps_networkParser_rowRead tail oracle frame hone remaining hcount, Option.bind_some,
      machineSteps_add, he, Option.bind_some]
    change machineSteps (networkParserPrefix ++ tail) oracle 2 mid = some (parserRowsAdvance mid remaining)
    rw [← hmid]
    exact machineSteps_networkParser_rowAdvance tail oracle mid hmidone remaining hmidcount
  · omega

/-- Data observations of a completed row slice; control and time are proved separately. -/
structure ParserRowsData (frame result : MachineState) (rows : List (List ℤ)) (rest : List Bool) : Prop where
  pointer : result.memory 5 = frame.memory 5 + 2 * rows.flatten.length
  one : result.memory 8 = 1
  memory : ∀ a, a < 4 ∨ 9 < a → result.memory a =
    storeWordsMemory frame.memory (frame.memory 5) (integerWords rows.flatten) a
  input : result.input = rest
  answer : result.answer = frame.answer
  output : result.outputRev = frame.outputRev
  query : result.queryRev = frame.queryRev
  history : result.queriesRev = frame.queriesRev

/-- Canonical integer pairs concatenate exactly in source order. -/
theorem integerWords_append (xs ys : List ℤ) : integerWords (xs ++ ys) = integerWords xs ++ integerWords ys := by
  simp only [integerWords, List.flatMap_append]

/-- Exact data-state composition through consecutive row slices. -/
theorem ParserRowsData.cons {frame mid result : MachineState} {row : List ℤ}
    {rows : List (List ℤ)} {midInput rest : List Bool}
    (hrow : ParserRowsData frame mid [row] midInput)
    (hrows : ParserRowsData mid result rows rest) : ParserRowsData frame result (row :: rows) rest := by
  constructor
  · rw [hrows.pointer, hrow.pointer]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]
    omega
  · exact hrows.one
  · intro a ha
    rw [hrows.memory a ha, hrow.pointer]
    simp only [List.flatten_singleton]
    rw [storeWordsMemory_congr_at mid.memory
      (storeWordsMemory frame.memory (frame.memory 5) (integerWords row)) _ _ a
      (by simpa only [List.flatten_singleton] using hrow.memory a ha)]
    rw [List.flatten_cons, integerWords_append, storeWordsMemory_append, integerWords_length]
  · exact hrows.input
  · exact hrows.answer.trans hrow.answer
  · exact hrows.output.trans hrow.output
  · exact hrows.query.trans hrow.query
  · exact hrows.history.trans hrow.history

/-- Data fields of the literal store result after the row-counter advance. -/
theorem parserRowsAdvance_store_data (frame : MachineState) (xs : List ℤ) (rest : List Bool)
    (remaining elapsed : ℕ) :
    ParserRowsData frame (parserRowsAdvance
      ((storeIntegersExitResult frame (frame.memory 5) xs (frame.memory 6) (frame.memory 7) rest).relocate 18 elapsed) remaining) [xs] rest := by
  constructor
  · simp [parserRowsAdvance, MachineState.relocate, storeIntegersExitResult,
      storeIntegersIterResult, storeIntegersState]
  · simp [parserRowsAdvance, MachineState.relocate, storeIntegersExitResult,
      storeIntegersIterResult, storeIntegersState]
  · intro a ha
    have h4 : a ≠ 4 := by omega
    have h5 : a ≠ 5 := by omega
    have h6 : a ≠ 6 := by omega
    have h7 : a ≠ 7 := by omega
    have h8 : a ≠ 8 := by omega
    have h9 : a ≠ 9 := by omega
    simp [parserRowsAdvance, MachineState.relocate, storeIntegersExitResult,
      storeIntegersIterResult, storeIntegersState, h4, h5, h6, h7, h8, h9]
  all_goals rfl

/-- Full row-list execution on the actual parser, with exact RAM contents and a bit-cost bound. -/
theorem machineSteps_networkParser_rows (tail : Program) (oracle : Oracle)
    (rows : List (List ℤ)) (frame : MachineState) (rest : List Bool) (N : ℕ)
    (hone : frame.memory 8 = 1) (hbase : 32 ≤ frame.memory 5)
    (hcount : frame.memory 9 = rows.length)
    (hcap : frame.memory 5 + 2 * rows.flatten.length + rows.length ≤ N) :
    ∃ result,
      machineSteps (networkParserPrefix ++ tail) oracle
        (9 * rows.flatten.length + 5 * rows.length + 1)
        (parserPhaseEntry frame 16 (rows.flatMap (encodeList encodeInt) ++ rest)) = some result ∧
      result.pc = 29 ∧ result.halted = false ∧ result.memory 9 = 0 ∧
      ParserRowsData frame result rows rest ∧
      result.elapsed ≤ frame.elapsed + 2 * (rows.flatten.flatMap encodeInt).length +
        (400 + 20 * wordLength N) * (rows.length + rows.flatten.length) + 22 := by
  induction rows generalizing frame with
  | nil =>
      let result : MachineState := { parserPhaseEntry frame 16 rest with pc := 29, elapsed := frame.elapsed + 22 }
      refine ⟨result, ?_, rfl, rfl, hcount, ?_, ?_⟩
      · simp [machineSteps, machineStep, networkParserPrefix, parserPhaseEntry, result,
          hcount, instructionCost, Instruction.immediates, wordLength]
      · constructor
        · simp [result, parserPhaseEntry]
        · exact hone
        · intro a ha; rfl
        all_goals rfl
      · simp [result]
  | cons row rows ih =>
      let nextInput := rows.flatMap (encodeList encodeInt) ++ rest
      obtain ⟨e, he, hc⟩ := machineSteps_networkParser_row tail oracle frame hone hbase
        rows.length hcount row nextInput
      let mid := parserRowsAdvance
        ((storeIntegersExitResult frame (frame.memory 5) row (frame.memory 6) (frame.memory 7) nextInput).relocate 18 e) rows.length
      have hd : ParserRowsData frame mid [row] nextInput :=
        parserRowsAdvance_store_data frame row nextInput rows.length e
      have hmidcount : mid.memory 9 = rows.length := by simp [mid, parserRowsAdvance]
      have hmidbase : 32 ≤ mid.memory 5 := by rw [hd.pointer]; omega
      have hmidcap : mid.memory 5 + 2 * rows.flatten.length + rows.length ≤ N := by
        rw [hd.pointer]
        simp only [List.flatten_cons, List.length_append, List.length_cons,
          List.flatten_nil, List.append_nil] at hcap ⊢
        omega
      obtain ⟨result, hrun, hpc, hhalt, hzero, hdata, htime⟩ :=
        ih mid hd.one hmidbase hmidcount hmidcap
      have hentry : parserPhaseEntry mid 16 nextInput = mid := by
        simp [mid, parserRowsAdvance, parserPhaseEntry, MachineState.relocate,
          storeIntegersExitResult, storeIntegersIterResult, storeIntegersState]
      refine ⟨result, ?_, hpc, hhalt, hzero, ParserRowsData.cons hd hdata, ?_⟩
      · have hfuel : 9 * (row :: rows).flatten.length + 5 * (row :: rows).length + 1 =
            (9 * row.length + 5) + (9 * rows.flatten.length + 5 * rows.length + 1) := by
          simp only [List.flatten_cons, List.length_append, List.length_cons]
          omega
        rw [hfuel, machineSteps_add]
        simp only [List.flatMap_cons, List.append_assoc]
        rw [he, Option.bind_some]
        change machineSteps (networkParserPrefix ++ tail) oracle
          (9 * rows.flatten.length + 5 * rows.length + 1) (parserPhaseEntry mid 16 nextInput) = some result at hrun
        rw [hentry] at hrun
        exact hrun
      · have hrowN : row.length ≤ N := by
          simp only [List.flatten_cons, List.length_append, List.length_cons] at hcap
          omega
        have hcountN : rows.length + 1 ≤ N := by
          simp only [List.flatten_cons, List.length_append, List.length_cons] at hcap
          omega
        have hrowEnd : frame.memory 5 + 2 * row.length ≤ N := by
          simp only [List.flatten_cons, List.length_append, List.length_cons] at hcap
          omega
        have hbody := storeIntegersBodyCost_le_of_end_le (frame.memory 5) row N hrowEnd
        have hwc := wordLength_mono hcountN
        have hwr := wordLength_mono hrowN
        have hbits : row.length.bits.length ≤ wordLength N := by
          rw [Nat.size_eq_bits_len]
          exact Nat.size_le.mpr (Nat.lt_of_le_of_lt hrowN Nat.lt_log2_self)
        have hmidtime : mid.elapsed ≤ frame.elapsed + 2 * (row.flatMap encodeInt).length +
            (400 + 20 * wordLength N) * (row.length + 1) := by
          change e + 42 + wordLength (rows.length + 1) ≤ _
          nlinarith
        simp only [List.flatten_cons, List.flatMap_append, List.length_append, List.length_cons]
        nlinarith

/-- Exact indexed heap contents, derived from the full memory equation. -/
theorem ParserRowsData.get {frame result : MachineState} {rows : List (List ℤ)} {rest : List Bool}
    (h : ParserRowsData frame result rows rest) (hbase : 32 ≤ frame.memory 5)
    (i : Fin (integerWords rows.flatten).length) :
    result.memory (frame.memory 5 + i.val) = (integerWords rows.flatten)[i.val] := by
  rw [h.memory _ (Or.inr (by omega)), storeWordsMemory_get]

/-- Header and other untouched RAM cells survive the concrete writes. -/
theorem ParserRowsData.outside {frame result : MachineState} {rows : List (List ℤ)} {rest : List Bool}
    (h : ParserRowsData frame result rows rest) (a : ℕ) (hc : a < 4 ∨ 9 < a)
    (ha : a < frame.memory 5 ∨ frame.memory 5 + 2 * rows.flatten.length ≤ a) :
    result.memory a = frame.memory a := by
  rw [h.memory a hc]
  apply storeWordsMemory_outside
  rwa [integerWords_length]

/-- Data observations of the actual bias-store result, including every signed RAM word. -/
theorem networkParser_bias_data (frame : MachineState) (xs : List ℤ) (rest : List Bool)
    (elapsed : ℕ) :
    ParserRowsData frame
      ((storeIntegersExitResult frame (frame.memory 5) xs (frame.memory 6) (frame.memory 7) rest).relocate 30 elapsed) [xs] rest := by
  constructor
  · simp [MachineState.relocate, storeIntegersExitResult, storeIntegersIterResult, storeIntegersState]
  · simp [MachineState.relocate, storeIntegersExitResult, storeIntegersIterResult, storeIntegersState]
  · intro a ha
    have h4 : a ≠ 4 := by omega
    have h5 : a ≠ 5 := by omega
    have h6 : a ≠ 6 := by omega
    have h7 : a ≠ 7 := by omega
    have h8 : a ≠ 8 := by omega
    simp [MachineState.relocate, storeIntegersExitResult, storeIntegersIterResult,
      storeIntegersState, h4, h5, h6, h7, h8]
  all_goals rfl

/-- Full actual bias phase with preserved row counter, exact data and a uniform address-cap cost. -/
theorem machineSteps_networkParser_bias_spec (tail : Program) (oracle : Oracle)
    (frame : MachineState) (hone : frame.memory 8 = 1) (hbase : 32 ≤ frame.memory 5)
    (xs : List ℤ) (rest : List Bool) (N : ℕ) (hcap : frame.memory 5 + 2 * xs.length ≤ N) :
    ∃ result,
      machineSteps (networkParserPrefix ++ tail) oracle (9 * xs.length + 2)
        (parserPhaseEntry frame 29 (encodeList encodeInt xs ++ rest)) = some result ∧
      result.pc = 39 ∧ result.halted = false ∧ result.memory 9 = frame.memory 9 ∧
      ParserRowsData frame result [xs] rest ∧
      result.elapsed ≤ frame.elapsed + 2 * (xs.flatMap encodeInt).length +
        (400 + 20 * wordLength N) * (xs.length + 1) := by
  obtain ⟨e, he, hc⟩ := machineSteps_networkParser_bias tail oracle frame hone hbase xs rest
  refine ⟨_, he, rfl, rfl, ?_, networkParser_bias_data frame xs rest e, ?_⟩
  · exact storeIntegersExitResult_outside frame (frame.memory 5) xs (frame.memory 6) (frame.memory 7) rest 9 (Or.inr (by omega)) (Or.inl (by omega))
  · have hbody := storeIntegersBodyCost_le_of_end_le (frame.memory 5) xs N hcap
    have hxN : xs.length ≤ N := by omega
    have hw := wordLength_mono hxN
    have hbits : xs.length.bits.length ≤ wordLength N := by
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le.mpr (Nat.lt_of_le_of_lt hxN Nat.lt_log2_self)
    change e ≤ _
    nlinarith

end Autoformalization.ReLUQuadrature
