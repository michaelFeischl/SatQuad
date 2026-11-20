module

public import Autoformalization.ReLUQuadrature.NetworkParserHeader
public import Autoformalization.ReLUQuadrature.NetworkParserRows
public import Autoformalization.ReLUQuadrature.NetworkParserFinish

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Actual one-layer parsing, from literal source bytes to the canonical RAM record. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

namespace Layer

def parameterRows {p n m : ℕ+} (A : Layer p n m) : List (List ℤ) :=
  List.ofFn fun i : Fin (m : ℕ) => List.ofFn fun j : Fin (n : ℕ) => (A.weight i j).val

def parameterBiases {p n m : ℕ+} (A : Layer p n m) : List ℤ :=
  List.ofFn fun i : Fin (m : ℕ) => (A.bias i).val

@[simp] theorem parameterRows_length {p n m : ℕ+} (A : Layer p n m) :
    A.parameterRows.length = (m : ℕ) := List.length_ofFn

@[simp] theorem parameterRows_flatten_length {p n m : ℕ+} (A : Layer p n m) :
    A.parameterRows.flatten.length = (m : ℕ) * (n : ℕ) := by
  rw [List.flatten_eq_flatMap, flatMap_length_eq_of_const _ id (n : ℕ) (by
    intro row hr
    simp only [parameterRows] at hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact List.length_ofFn), parameterRows_length]

@[simp] theorem parameterBiases_length {p n m : ℕ+} (A : Layer p n m) :
    A.parameterBiases.length = (m : ℕ) := List.length_ofFn

/-- All dimension and outer matrix-count fields are still present in the source input. -/
theorem encode_rows_biases {p n m : ℕ+} (A : Layer p n m) :
    A.encode = encodeNat n ++ encodeNat m ++ encodeNat m ++
      A.parameterRows.flatMap (encodeList encodeInt) ++ encodeList encodeInt A.parameterBiases := by
  simp only [encode, parameterRows, parameterBiases, encodeList, List.length_ofFn, List.append_assoc]

/-- The compact RAM schema retains the exact signed source order. -/
theorem parameterWords_rows_biases {p n m : ℕ+} (A : Layer p n m) (tag : Bool) :
    tag.toNat :: A.parameterWords = [tag.toNat, (n : ℕ), (m : ℕ)] ++
      integerWords (A.parameterRows ++ [A.parameterBiases]).flatten := by
  simp [parameterWords, parameterRows, parameterBiases, integerWords,
    List.flatMap_append, List.flatten_append]
  rw [List.flatten_eq_flatMap, List.flatMap_assoc]
  rfl

/-- The coefficient payload excludes only actual length headers, hence fits in the source layer bytes. -/
theorem parameterPayload_length_le_encode {p n m : ℕ+} (A : Layer p n m) :
    (A.parameterRows.flatten.flatMap encodeInt).length +
      (A.parameterBiases.flatMap encodeInt).length ≤ A.encode.length := by
  have hrows (rows : List (List ℤ)) :
      (rows.flatten.flatMap encodeInt).length ≤ (rows.flatMap (encodeList encodeInt)).length := by
    induction rows with
    | nil => simp
    | cons row rows ih =>
      simp only [List.flatten_cons, List.flatMap_append, List.flatMap_cons, List.length_append,
        encodeList]
      omega
  have h := hrows A.parameterRows
  rw [A.encode_rows_biases]
  simp only [List.length_append, encodeList]
  omega

end Layer

/-- Derived observation composition for any two successive row slices. -/
theorem ParserRowsData.append {frame mid result : MachineState} {xs ys : List (List ℤ)}
    {midInput rest : List Bool} (hx : ParserRowsData frame mid xs midInput)
    (hy : ParserRowsData mid result ys rest) : ParserRowsData frame result (xs ++ ys) rest := by
  constructor
  · rw [hy.pointer, hx.pointer]
    simp only [List.flatten_append, List.length_append]
    omega
  · exact hy.one
  · intro a ha
    rw [hy.memory a ha, hx.pointer]
    rw [storeWordsMemory_congr_at mid.memory
      (storeWordsMemory frame.memory (frame.memory 5) (integerWords xs.flatten)) _ _ a (hx.memory a ha)]
    rw [List.flatten_append, integerWords_append, storeWordsMemory_append, integerWords_length]
  · exact hy.input
  · exact hy.answer.trans hx.answer
  · exact hy.output.trans hx.output
  · exact hy.query.trans hx.query
  · exact hy.history.trans hx.history

/-- Resetting the phase markers is an identity when those markers already hold. -/
theorem parserPhaseEntry_eq_self (s : MachineState) (pc : ℕ) (input : List Bool)
    (hpc : s.pc = pc) (hin : s.input = input) (hh : s.halted = false) :
    parserPhaseEntry s pc input = s := by
  cases s
  simp_all [parserPhaseEntry]

/-- Actual returned state agrees with the explicit finishing entry when its controls are established. -/
theorem networkParserFinishInput_eq_self (s : MachineState) (tag : Bool) (width depth previous : ℕ)
    (hpc : s.pc = 39) (hh : s.halted = false) (h8 : s.memory 8 = 1)
    (h10 : s.memory 10 = tag.toNat) (h12 : s.memory 12 = width)
    (h13 : s.memory 13 = depth) (h14 : s.memory 14 = previous) :
    networkParserFinishInput s tag width depth previous = s := by
  have hm : (fun a => if a = 8 then 1 else if a = 10 then tag.toNat else
      if a = 12 then width else if a = 13 then depth else if a = 14 then previous else s.memory a) = s.memory := by
    funext a
    split_ifs <;> subst_vars <;> simp_all
  unfold networkParserFinishInput
  rw [hm, ← hpc, ← hh]

/-- Consecutive actual row and bias phases, with a single combined data and cost invariant. -/
theorem machineSteps_networkParser_rows_bias (tail : Program) (oracle : Oracle)
    (frame : MachineState) (rows : List (List ℤ)) (bias : List ℤ) (rest : List Bool) (N : ℕ)
    (hone : frame.memory 8 = 1) (hbase : 32 ≤ frame.memory 5)
    (hcount : frame.memory 9 = rows.length)
    (hrowcap : frame.memory 5 + 2 * rows.flatten.length + rows.length ≤ N)
    (hbiascap : frame.memory 5 + 2 * rows.flatten.length + 2 * bias.length ≤ N) :
    ∃ result,
      machineSteps (networkParserPrefix ++ tail) oracle
        ((9 * rows.flatten.length + 5 * rows.length + 1) + (9 * bias.length + 2))
        (parserPhaseEntry frame 16
          (rows.flatMap (encodeList encodeInt) ++ (encodeList encodeInt bias ++ rest))) = some result ∧
      result.pc = 39 ∧ result.halted = false ∧ result.memory 9 = 0 ∧
      ParserRowsData frame result (rows ++ [bias]) rest ∧
      result.elapsed ≤ frame.elapsed + 2 * (rows.flatten.flatMap encodeInt).length +
        2 * (bias.flatMap encodeInt).length +
        (400 + 20 * wordLength N) * (rows.length + rows.flatten.length + bias.length + 1) + 22 := by
  obtain ⟨mid, hr, hpc, hh, hz, hd, hc⟩ :=
    machineSteps_networkParser_rows tail oracle rows frame (encodeList encodeInt bias ++ rest)
      N hone hbase hcount hrowcap
  have hmbase : 32 ≤ mid.memory 5 := by rw [hd.pointer]; omega
  have hmcap : mid.memory 5 + 2 * bias.length ≤ N := by rwa [hd.pointer]
  obtain ⟨result, hb, hbpc, hbh, hbzero, hbd, hbc⟩ :=
    machineSteps_networkParser_bias_spec tail oracle mid hd.one hmbase bias rest N hmcap
  have hentry := parserPhaseEntry_eq_self mid 29 (encodeList encodeInt bias ++ rest) hpc hd.input hh
  refine ⟨result, ?_, hbpc, hbh, hbzero.trans hz, hd.append hbd, ?_⟩
  · rw [machineSteps_add, hr, Option.bind_some]
    rwa [hentry] at hb
  · nlinarith only [hc, hbc]

/-- Literal source bytes for one tagged affine layer, with an arbitrary following input suffix. -/
def parserLayerInput {p n m : ℕ+} (frame : MachineState) (base : ℕ) (tag : Bool)
    (A : Layer p n m) (rest : List Bool) : MachineState :=
  parserHeaderInput frame base ([tag] ++ (if tag then encodeNat m else []) ++ A.encode ++ rest)

/-- Exact sum of the already checked four phase lengths. -/
def parserLayerSteps (tag : Bool) (n m previous : ℕ) : ℕ :=
  (11 + tag.toNat) + ((9 * (m * n) + 5 * m + 1) + (9 * m + 2)) +
    networkParserFinishSteps tag m previous

/-- Observations produced by actual one-layer execution, not input assumptions. -/
structure ParserLayerData {p n m : ℕ+} (frame result : MachineState) (base : ℕ)
    (tag : Bool) (A : Layer p n m) (rest : List Bool) : Prop where
  pointer : result.memory 5 = base + (tag.toNat :: A.parameterWords).length
  one : result.memory 8 = 1
  tagValue : result.memory 10 = tag.toNat
  inputWidth : result.memory 11 = (n : ℕ)
  outputWidth : result.memory 12 = (m : ℕ)
  depth : result.memory 13 = frame.memory 13 + 1
  maxWidth : result.memory 14 = max (frame.memory 14) (m : ℕ)
  memory : ∀ a, a < 4 ∨ 15 < a → result.memory a =
    storeWordsMemory frame.memory base (tag.toNat :: A.parameterWords) a
  input : result.input = rest
  answer : result.answer = frame.answer
  output : result.outputRev = frame.outputRev
  query : result.queryRev = frame.queryRev
  history : result.queriesRev = frame.queriesRev

private theorem layerControl_ne {a i : ℕ} (ha : a < 4 ∨ 15 < a) (hi : 4 ≤ i ∧ i ≤ 15) : a ≠ i := by
  omega

private theorem finish_memory_outside (frame : MachineState) (tag : Bool) (width depth previous a : ℕ)
    (ha : a < 4 ∨ 15 < a) :
    (networkParserFinishOutput frame tag width depth previous).memory a = frame.memory a := by
  have h8 := layerControl_ne ha (show 4 ≤ 8 ∧ 8 ≤ 15 by decide)
  have h10 := layerControl_ne ha (show 4 ≤ 10 ∧ 10 ≤ 15 by decide)
  have h12 := layerControl_ne ha (show 4 ≤ 12 ∧ 12 ≤ 15 by decide)
  have h13 := layerControl_ne ha (show 4 ≤ 13 ∧ 13 ≤ 15 by decide)
  have h14 := layerControl_ne ha (show 4 ≤ 14 ∧ 14 ≤ 15 by decide)
  have h15 := layerControl_ne ha (show 4 ≤ 15 ∧ 15 ≤ 15 by decide)
  simp only [networkParserFinishOutput, networkParserFinishInput, h8, h10, h12, h13, h14, h15, ↓reduceIte]

private theorem parserLayer_cost_absorb (T M W : ℕ) (hw : 0 < W) :
    (400 + 20 * W) * (M + T + M + 1) + 22 + 366 * W ≤
      2000 * (T + M + 1) * W := by
  have ha : 400 + 20 * W ≤ 420 * W := by omega
  have hb : M + T + M + 1 ≤ 2 * (T + M + 1) := by omega
  have hc := Nat.mul_le_mul ha hb
  have hd := Nat.mul_le_mul_left (388 * W) (show 1 ≤ T + M + 1 by omega)
  have he : 22 + 366 * W ≤ 388 * W := by omega
  nlinarith only [hc, hd, he]

private theorem parserLayer_cost_combine (start header mid finish bytes dw db T M W : ℕ)
    (hw : 0 < W) (hh : header ≤ start + 220 * W)
    (hm : mid ≤ header + 2 * dw + 2 * db + (400 + 20 * W) * (M + T + M + 1) + 22)
    (hf : finish ≤ mid + 146 * W) (hb : dw + db ≤ bytes) :
    finish ≤ start + 2 * bytes + 2000 * (T + M + 1) * W := by
  have hc := parserLayer_cost_absorb T M W hw
  omega

/-- Actual full one-layer parse, with source record, architectural updates and bit-cost bound. -/
theorem machineSteps_networkParser_layer {p n m : ℕ+} (tail : Program) (oracle : Oracle)
    (frame : MachineState) (base : ℕ) (hb : 32 ≤ base) (tag : Bool) (A : Layer p n m)
    (rest : List Bool) (N : ℕ)
    (hcap : base + 3 + 2 * ((m : ℕ) * (n : ℕ)) + 2 * (m : ℕ) ≤ N)
    (hdepth : frame.memory 13 ≤ N) (hmax : frame.memory 14 ≤ N) :
    ∃ result,
      machineSteps (networkParserPrefix ++ tail) oracle
        (parserLayerSteps tag n m (frame.memory 14)) (parserLayerInput frame base tag A rest) = some result ∧
      result.pc = (if tag then 4 else 45) ∧ result.halted = false ∧
      ParserLayerData frame result base tag A rest ∧
      result.elapsed ≤ frame.elapsed + 2 * A.encode.length +
        2000 * ((m : ℕ) * (n : ℕ) + (m : ℕ) + 1) * wordLength N := by
  let rows := A.parameterRows
  let bias := A.parameterBiases
  let afterHeader := rows.flatMap (encodeList encodeInt) ++ (encodeList encodeInt bias ++ rest)
  let header := parserHeaderResult frame base tag n m afterHeader
  have hrowslen : rows.length = (m : ℕ) := A.parameterRows_length
  have hflatlen : rows.flatten.length = (m : ℕ) * (n : ℕ) := A.parameterRows_flatten_length
  have hbiaslen : bias.length = (m : ℕ) := A.parameterBiases_length
  have hheaderRun : machineSteps (networkParserPrefix ++ tail) oracle (11 + tag.toNat)
      (parserLayerInput frame base tag A rest) = some header := by
    simpa only [parserLayerInput, A.encode_rows_biases, List.append_assoc,
      header, afterHeader, rows, bias] using
      machineSteps_parserHeader tail oracle frame base hb tag n m afterHeader
  obtain ⟨hpc, hhalt, hptr, hone, hcount, htag, hn, hm, hd, hmaxval,
      hin, hans, houtbuf, hquery, hhistory, htime⟩ :=
    parserHeaderResult_observations frame base hb tag n m afterHeader
  have hheaderbase : 32 ≤ header.memory 5 := by rw [hptr]; omega
  have hrowcap : header.memory 5 + 2 * rows.flatten.length + rows.length ≤ N := by
    rw [hptr, hflatlen, hrowslen]
    omega
  have hbiascap : header.memory 5 + 2 * rows.flatten.length + 2 * bias.length ≤ N := by
    rwa [hptr, hflatlen, hbiaslen]
  obtain ⟨mid, hrowsRun, hmidpc, hmidhalt, hmidzero, hdata, hmidtime⟩ :=
    machineSteps_networkParser_rows_bias tail oracle header rows bias rest N hone hheaderbase
      (hcount.trans hrowslen.symm) hrowcap hbiascap
  have hentry : parserPhaseEntry header 16 afterHeader = header :=
    parserPhaseEntry_eq_self header 16 afterHeader hpc hin hhalt
  change machineSteps (networkParserPrefix ++ tail) oracle
    ((9 * rows.flatten.length + 5 * rows.length + 1) + (9 * bias.length + 2))
    (parserPhaseEntry header 16 afterHeader) = some mid at hrowsRun
  rw [hentry, hflatlen, hrowslen, hbiaslen] at hrowsRun
  have hmetadata (a : ℕ) (ha : 10 ≤ a ∧ a ≤ 14) : mid.memory a = header.memory a := by
    apply hdata.outside a (Or.inr (by omega))
    left
    rw [hptr]
    omega
  have hfinishEntry : networkParserFinishInput mid tag m (frame.memory 13) (frame.memory 14) = mid :=
    networkParserFinishInput_eq_self mid tag m _ _ hmidpc hmidhalt hdata.one
      ((hmetadata 10 (by decide)).trans htag) ((hmetadata 12 (by decide)).trans hm)
      ((hmetadata 13 (by decide)).trans hd) ((hmetadata 14 (by decide)).trans hmaxval)
  let result := networkParserFinishOutput mid tag m (frame.memory 13) (frame.memory 14)
  have hfinishRun : machineSteps (networkParserPrefix ++ tail) oracle
      (networkParserFinishSteps tag m (frame.memory 14)) mid = some result := by
    have h := machineSteps_networkParser_finish tail oracle mid tag m (frame.memory 13) (frame.memory 14)
    rwa [hfinishEntry] at h
  refine ⟨result, ?_, rfl, rfl, ?_, ?_⟩
  · unfold parserLayerSteps
    rw [machineSteps_add, machineSteps_add, hheaderRun, Option.bind_some, hrowsRun,
      Option.bind_some, hfinishRun]
  · constructor
    · change mid.memory 5 = _
      rw [hdata.pointer, hptr, A.parameterWords_rows_biases tag, List.length_append, integerWords_length]
      simp only [List.length_cons, List.length_nil, rows, bias]
      omega
    · rfl
    · rfl
    · exact (hmetadata 11 (by decide)).trans hn
    · rfl
    · rfl
    · rfl
    · intro a ha
      change (networkParserFinishOutput mid tag m (frame.memory 13) (frame.memory 14)).memory a = _
      rw [finish_memory_outside mid tag m _ _ a ha,
        hdata.memory a (ha.imp id (fun h => lt_trans (by decide : 9 < 15) h)), hptr,
        A.parameterWords_rows_biases tag, storeWordsMemory_append]
      apply storeWordsMemory_congr_at
      exact parserHeaderResult_memory frame base tag n m afterHeader a
        (layerControl_ne ha (by decide)) (layerControl_ne ha (by decide))
        (layerControl_ne ha (by decide)) (layerControl_ne ha (by decide))
        (layerControl_ne ha (by decide)) (layerControl_ne ha (by decide))
        (layerControl_ne ha (by decide))
    · exact hdata.input
    · exact hdata.answer.trans hans
    · exact hdata.output.trans houtbuf
    · exact hdata.query.trans hquery
    · exact hdata.history.trans hhistory
  · have hmN : (m : ℕ) ≤ N := by omega
    have hnprod : (n : ℕ) ≤ (m : ℕ) * (n : ℕ) := Nat.le_mul_of_pos_left _ m.pos
    have hnN : (n : ℕ) ≤ N := by omega
    have hcostHeader := parserHeaderCost_le base n m N tag (by omega) hnN hmN
    have hcostFinish := networkParserFinishCost_le tag m (frame.memory 13) (frame.memory 14)
      N hmN hdepth hmax
    have hheaderTime : header.elapsed ≤ frame.elapsed + 220 * wordLength N := by
      rw [htime]
      exact Nat.add_le_add_left hcostHeader _
    have hfinishTime : result.elapsed ≤ mid.elapsed + 146 * wordLength N :=
      Nat.add_le_add_left hcostFinish _
    rw [hrowslen, hflatlen, hbiaslen] at hmidtime
    exact parserLayer_cost_combine frame.elapsed header.elapsed mid.elapsed result.elapsed
      A.encode.length (rows.flatten.flatMap encodeInt).length (bias.flatMap encodeInt).length
      ((m : ℕ) * (n : ℕ)) m (wordLength N) (wordLength_pos N)
      hheaderTime hmidtime hfinishTime A.parameterPayload_length_le_encode

/-- Closed formula for the exact executed instruction count, including both optional branches. -/
theorem parserLayerSteps_eq (tag : Bool) (n m previous : ℕ) :
    parserLayerSteps tag n m previous =
      18 + 2 * tag.toNat + 9 * (m * n) + 14 * m + (if previous < m then 1 else 0) := by
  cases tag <;> simp [parserLayerSteps, networkParserFinishSteps] <;> omega

theorem ParserLayerData.get {p n m : ℕ+} {frame result : MachineState} {base : ℕ}
    {tag : Bool} {A : Layer p n m} {rest : List Bool}
    (h : ParserLayerData frame result base tag A rest) (hb : 32 ≤ base)
    (i : Fin (tag.toNat :: A.parameterWords).length) :
    result.memory (base + i.val) = (tag.toNat :: A.parameterWords)[i.val] := by
  rw [h.memory _ (Or.inr (by omega)), storeWordsMemory_get]

theorem ParserLayerData.outside {p n m : ℕ+} {frame result : MachineState} {base : ℕ}
    {tag : Bool} {A : Layer p n m} {rest : List Bool}
    (h : ParserLayerData frame result base tag A rest) (a : ℕ) (hc : a < 4 ∨ 15 < a)
    (ha : a < base ∨ base + (tag.toNat :: A.parameterWords).length ≤ a) :
    result.memory a = frame.memory a := by
  rw [h.memory a hc, storeWordsMemory_outside frame.memory base _ a ha]

end Autoformalization.ReLUQuadrature
