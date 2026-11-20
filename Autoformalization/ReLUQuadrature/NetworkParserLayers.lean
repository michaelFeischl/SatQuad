module

public import Autoformalization.ReLUQuadrature.NetworkParserLayer

import Init.Omega
import Mathlib.Tactic.Linarith

/-! Actual recursive parsing of all source layers, with exact RAM and accumulated bit costs. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

namespace Layers

/-- Exact instruction count, following the source layer recursion and actual maximum updates. -/
def parserSteps {p n : ℕ+} : Layers p n → ℕ → ℕ
  | .output _, previous => parserLayerSteps false n 1 previous
  | .hidden width _ tail, previous =>
      parserLayerSteps true n width previous + tail.parserSteps (max previous width)

end Layers

/-- A source record pays for every actual parser instruction, including optional branches. -/
theorem parserLayerSteps_le_record {p n m : ℕ+} (A : Layer p n m) (tag : Bool) (previous : ℕ) :
    parserLayerSteps tag n m previous ≤ 7 * (tag.toNat :: A.parameterWords).length := by
  rw [parserLayerSteps_eq, List.length_cons, A.parameterWords_length]
  have ht : tag.toNat ≤ 1 := by cases tag <;> decide
  have hc : (if previous < (m : ℕ) then 1 else 0) ≤ (1 : ℕ) := by split_ifs <;> decide
  simp only [Nat.mul_assoc]
  omega

theorem Layers.parserSteps_le_record {p n : ℕ+} (N : Layers p n) (previous : ℕ) :
    N.parserSteps previous ≤ 7 * N.parameterWords.length := by
  induction N generalizing previous with
  | output A => exact parserLayerSteps_le_record A false previous
  | hidden width A tail ih =>
    have ha := parserLayerSteps_le_record A true previous
    have ht := ih (max previous width)
    simp only [Layers.parserSteps, Layers.parameterWords, List.length_cons, List.length_append,
      Bool.toNat_true] at *
    omega

/-- Complete data observations constructed by a successful recursive parser execution. -/
structure ParserLayersData {p n : ℕ+} (frame result : MachineState) (base : ℕ)
    (N : Layers p n) (rest : List Bool) : Prop where
  pointer : result.memory 5 = base + N.parameterWords.length
  one : result.memory 8 = 1
  depth : result.memory 13 = frame.memory 13 + N.depth
  maxWidth : result.memory 14 = max (frame.memory 14) N.maxWidth
  memory : ∀ a, a < 4 ∨ 15 < a → result.memory a =
    storeWordsMemory frame.memory base N.parameterWords a
  input : result.input = rest
  answer : result.answer = frame.answer
  output : result.outputRev = frame.outputRev
  query : result.queryRev = frame.queryRev
  history : result.queriesRev = frame.queriesRev

/-- Writing back an already established register value changes no state. -/
theorem MachineState.write_eq_self (s : MachineState) (a v : ℕ) (h : s.memory a = v) :
    s.write a v = s := by
  have hm : (fun i => if i = a then v else s.memory i) = s.memory := by
    funext i
    by_cases hi : i = a
    · subst i; simp [h]
    · simp [hi]
  simp only [MachineState.write, hm]

/-- The source parser's explicit next-layer entry agrees with the actually returned running state. -/
theorem parserHeaderInput_eq_self (s : MachineState) (base : ℕ) (input : List Bool)
    (hpc : s.pc = 4) (hh : s.halted = false) (hin : s.input = input)
    (hp : s.memory 5 = base) (ho : s.memory 8 = 1) : parserHeaderInput s base input = s := by
  unfold parserHeaderInput
  rw [s.write_eq_self 5 base hp, s.write_eq_self 8 1 ho, ← hpc, ← hh, ← hin]

/-- Terminal affine output gives the complete one-node source record. -/
theorem ParserLayerData.toOutput {p n : ℕ+} {frame result : MachineState} {base : ℕ}
    {A : Layer p n 1} {rest : List Bool} (h : ParserLayerData frame result base false A rest)
    (hcover : (n : ℕ) ≤ frame.memory 14) :
    ParserLayersData frame result base (.output A) rest := by
  constructor
  · exact h.pointer
  · exact h.one
  · exact h.depth
  · change result.memory 14 = max (frame.memory 14) (max (n : ℕ) 1)
    rw [← max_assoc, max_eq_left hcover]
    exact h.maxWidth
  · exact h.memory
  · exact h.input
  · exact h.answer
  · exact h.output
  · exact h.query
  · exact h.history

/-- Sequential actual data frames concatenate to the full hidden-layer source record. -/
theorem ParserLayerData.thenLayers {p n width : ℕ+} {frame mid result : MachineState} {base : ℕ}
    {A : Layer p n width} {tail : Layers p width} {midInput rest : List Bool}
    (h : ParserLayerData frame mid base true A midInput)
    (ht : ParserLayersData mid result (base + (1 :: A.parameterWords).length) tail rest)
    (hcover : (n : ℕ) ≤ frame.memory 14) :
    ParserLayersData frame result base (.hidden width A tail) rest := by
  constructor
  · rw [ht.pointer]
    simp only [Layers.parameterWords, List.length_cons, List.length_append]
    omega
  · exact ht.one
  · rw [ht.depth, h.depth]
    simp only [Layers.depth]
    omega
  · rw [ht.maxWidth, h.maxWidth]
    simp only [Layers.maxWidth, ← max_assoc, max_eq_left hcover]
  · intro a ha
    rw [ht.memory a ha]
    rw [storeWordsMemory_congr_at mid.memory
      (storeWordsMemory frame.memory base (1 :: A.parameterWords)) _ _ a (h.memory a ha)]
    rw [← storeWordsMemory_append]
    rfl
  · exact ht.input
  · exact ht.answer.trans h.answer
  · exact ht.output.trans h.output
  · exact ht.query.trans h.query
  · exact ht.history.trans h.history

private theorem layerWork_le_record {p n m : ℕ+} (A : Layer p n m) (tag : Bool) :
    (m : ℕ) * (n : ℕ) + (m : ℕ) + 1 ≤ (tag.toNat :: A.parameterWords).length := by
  rw [List.length_cons, A.parameterWords_length]
  simp only [Nat.mul_assoc]
  omega

private theorem parserLayers_cost_sum (start mid finish firstBytes restBytes allBytes firstWork restWork allWork W : ℕ)
    (hm : mid ≤ start + 2 * firstBytes + 2000 * firstWork * W)
    (hf : finish ≤ mid + 2 * restBytes + 2000 * restWork * W)
    (hb : firstBytes + restBytes ≤ allBytes) (hw : firstWork + restWork ≤ allWork) :
    finish ≤ start + 2 * allBytes + 2000 * allWork * W := by
  have hwork := Nat.mul_le_mul_right W (Nat.mul_le_mul_left 2000 hw)
  nlinarith only [hm, hf, hb, hwork]

/-- Parse the complete literal source layer sequence, deriving every frame and resource invariant. -/
theorem machineSteps_networkParser_layers {p n : ℕ+} (layers : Layers p n)
    (programTail : Program) (oracle : Oracle) (frame : MachineState) (base : ℕ) (hbase : 32 ≤ base)
    (rest : List Bool) (cap : ℕ) (hcover : (n : ℕ) ≤ frame.memory 14)
    (hrecord : base + layers.parameterWords.length ≤ cap)
    (hdepth : frame.memory 13 + layers.depth ≤ cap)
    (hwidth : max (frame.memory 14) layers.maxWidth ≤ cap) :
    ∃ result,
      machineSteps (networkParserPrefix ++ programTail) oracle (layers.parserSteps (frame.memory 14))
        (parserHeaderInput frame base (layers.encode ++ rest)) = some result ∧
      result.pc = 45 ∧ result.halted = false ∧ ParserLayersData frame result base layers rest ∧
      result.elapsed ≤ frame.elapsed + 2 * layers.encode.length +
        2000 * layers.parameterWords.length * wordLength cap := by
  induction layers generalizing frame base with
  | @output n A =>
    have hlocalcap : base + 3 + 2 * (((1 : ℕ+) : ℕ) * (n : ℕ)) + 2 * ((1 : ℕ+) : ℕ) ≤ cap := by
      simp only [Layers.parameterWords, List.length_cons, Layer.parameterWords_length,
        Nat.mul_assoc] at hrecord
      omega
    have hd : frame.memory 13 ≤ cap := by
      simp only [Layers.depth] at hdepth
      omega
    have hw : frame.memory 14 ≤ cap := (le_max_left _ _).trans hwidth
    obtain ⟨result, hrun, hpc, hh, hdata, htime⟩ :=
      machineSteps_networkParser_layer programTail oracle frame base hbase false A rest cap hlocalcap hd hw
    refine ⟨result, ?_, hpc, hh, hdata.toOutput hcover, ?_⟩
    · simpa only [Layers.parserSteps, parserLayerInput, Layers.encode, List.append_assoc,
        Bool.false_eq_true, ite_false, List.nil_append, List.append_nil, PNat.val_ofNat] using hrun
    · have hb : A.encode.length ≤ (Layers.output A).encode.length := by
        simp only [Layers.encode, List.length_append, List.length_cons, List.length_nil]
        omega
      have hwork := Nat.mul_le_mul_right (wordLength cap)
        (Nat.mul_le_mul_left 2000 (layerWork_le_record A false))
      exact htime.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hb) _) hwork)
  | @hidden n width A tail ih =>
    let nextBase := base + (1 :: A.parameterWords).length
    have hfront : (1 :: A.parameterWords).length =
        3 + 2 * ((width : ℕ) * (n : ℕ)) + 2 * (width : ℕ) := by
      rw [List.length_cons, A.parameterWords_length]
      simp only [Nat.mul_assoc]
      omega
    have hrecords : (Layers.hidden width A tail).parameterWords.length =
        (1 :: A.parameterWords).length + tail.parameterWords.length := by
      simp only [Layers.parameterWords, List.length_cons, List.length_append]
      omega
    have hlocalcap : base + 3 + 2 * ((width : ℕ) * (n : ℕ)) + 2 * (width : ℕ) ≤ cap := by
      rw [hrecords, hfront] at hrecord
      omega
    have hd : frame.memory 13 ≤ cap := by omega
    have hw : frame.memory 14 ≤ cap := (le_max_left _ _).trans hwidth
    obtain ⟨mid, hrun, hpc, hh, hdata, htime⟩ :=
      machineSteps_networkParser_layer programTail oracle frame base hbase true A (tail.encode ++ rest)
        cap hlocalcap hd hw
    have hnextbase : 32 ≤ nextBase := by dsimp only [nextBase]; omega
    have hnextrecord : nextBase + tail.parameterWords.length ≤ cap := by
      dsimp only [nextBase]
      rw [hrecords] at hrecord
      omega
    have hnextdepth : mid.memory 13 + tail.depth ≤ cap := by
      rw [hdata.depth]
      simp only [Layers.depth] at hdepth
      omega
    have hnextcover : (width : ℕ) ≤ mid.memory 14 := by
      rw [hdata.maxWidth]
      exact le_max_right _ _
    have hnextwidth : max (mid.memory 14) tail.maxWidth ≤ cap := by
      rw [hdata.maxWidth]
      have hN : (Layers.hidden width A tail).maxWidth ≤ cap := (le_max_right _ _).trans hwidth
      exact max_le (max_le hw ((Layers.hiddenWidth_le_maxWidth width A tail).trans hN))
        ((Layers.tail_maxWidth_le width A tail).trans hN)
    obtain ⟨result, htail, hrpc, hrhalt, hrdata, hrtime⟩ :=
      ih mid nextBase hnextbase hnextcover hnextrecord hnextdepth hnextwidth
    have hentry : parserHeaderInput mid nextBase (tail.encode ++ rest) = mid :=
      parserHeaderInput_eq_self mid nextBase _ hpc hh hdata.input hdata.pointer hdata.one
    rw [hentry, hdata.maxWidth] at htail
    have hinput : parserLayerInput frame base true A (tail.encode ++ rest) =
        parserHeaderInput frame base ((Layers.hidden width A tail).encode ++ rest) := by
      simp only [parserLayerInput, Layers.encode, ite_true, List.append_assoc]
    rw [hinput] at hrun
    refine ⟨result, ?_, hrpc, hrhalt, hdata.thenLayers hrdata hcover, ?_⟩
    · rw [Layers.parserSteps, machineSteps_add, hrun, Option.bind_some]
      exact htail
    · have hb : A.encode.length + tail.encode.length ≤ (Layers.hidden width A tail).encode.length := by
        simp only [Layers.encode, List.length_append, List.length_cons, List.length_nil]
        omega
      have hwork : (width : ℕ) * (n : ℕ) + (width : ℕ) + 1 + tail.parameterWords.length ≤
          (Layers.hidden width A tail).parameterWords.length := by
        rw [hrecords]
        exact Nat.add_le_add_right (layerWork_le_record A true) _
      exact parserLayers_cost_sum frame.elapsed mid.elapsed result.elapsed A.encode.length
        tail.encode.length (Layers.hidden width A tail).encode.length
        ((width : ℕ) * (n : ℕ) + (width : ℕ) + 1) tail.parameterWords.length
        (Layers.hidden width A tail).parameterWords.length (wordLength cap) htime hrtime hb hwork

/-- Indexed access to every exact source-record word after complete layer parsing. -/
theorem ParserLayersData.get {p n : ℕ+} {frame result : MachineState} {base : ℕ}
    {layers : Layers p n} {rest : List Bool} (h : ParserLayersData frame result base layers rest)
    (hb : 32 ≤ base) (i : Fin layers.parameterWords.length) :
    result.memory (base + i.val) = layers.parameterWords[i.val] := by
  rw [h.memory _ (Or.inr (by omega)), storeWordsMemory_get]

theorem ParserLayersData.outside {p n : ℕ+} {frame result : MachineState} {base : ℕ}
    {layers : Layers p n} {rest : List Bool} (h : ParserLayersData frame result base layers rest)
    (a : ℕ) (hc : a < 4 ∨ 15 < a)
    (ha : a < base ∨ base + layers.parameterWords.length ≤ a) :
    result.memory a = frame.memory a := by
  rw [h.memory a hc, storeWordsMemory_outside frame.memory base _ a ha]

end Autoformalization.ReLUQuadrature
