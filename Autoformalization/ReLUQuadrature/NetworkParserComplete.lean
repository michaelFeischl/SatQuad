module

public import Autoformalization.ReLUQuadrature.NetworkParserLayers
public import Autoformalization.ReLUQuadrature.NetworkInputSize

import Mathlib.Tactic.Linarith

/-! Initialization and complete actual network-record parsing, with all caps discharged from S. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

private theorem depth_le_size (Φ : Network) (m : ℕ) : Φ.depth ≤ Φ.S m := by
  have h := Nat.le_mul_of_pos_right Φ.depth
    (Nat.mul_pos (Nat.mul_pos (pow_pos Φ.one_le_maxWidth 2) Φ.p.pos) (Φ.B_pos m))
  simpa only [Network.S, Nat.mul_assoc] using h

private theorem width_le_size (Φ : Network) (m : ℕ) : Φ.maxWidth ≤ Φ.S m := by
  have hsq : Φ.maxWidth ≤ Φ.maxWidth ^ 2 := by
    simpa only [pow_two] using Nat.le_mul_of_pos_right Φ.maxWidth Φ.one_le_maxWidth
  have hl := Nat.le_mul_of_pos_left (Φ.maxWidth ^ 2) Φ.depth_pos
  have hp := Nat.le_mul_of_pos_right (Φ.depth * Φ.maxWidth ^ 2) Φ.p.pos
  have hb := Nat.le_mul_of_pos_right (Φ.depth * Φ.maxWidth ^ 2 * (Φ.p : ℕ)) (Φ.B_pos m)
  exact hsq.trans (hl.trans (hp.trans hb))

/-- Complete parser observations relative to the original frame, before initialization. -/
structure ParserNetworkData (frame result : MachineState) (Φ : Network) (rest : List Bool) : Prop where
  pointer : result.memory 5 = 32 + Φ.layers.parameterWords.length
  one : result.memory 8 = 1
  depth : result.memory 13 = Φ.depth
  maxWidth : result.memory 14 = Φ.maxWidth
  memory : ∀ a, a < 4 ∨ 15 < a → result.memory a =
    storeWordsMemory frame.memory 32 Φ.layers.parameterWords a
  input : result.input = rest
  answer : result.answer = frame.answer
  output : result.outputRev = frame.outputRev
  query : result.queryRev = frame.queryRev
  history : result.queriesRev = frame.queriesRev

private theorem initialized_memory_outside (frame : MachineState) (a : ℕ) (ha : a < 4 ∨ 15 < a) :
    (networkParserInitializedState frame).memory a = frame.memory a := by
  have h5 : a ≠ 5 := by omega
  have h8 : a ≠ 8 := by omega
  have h13 : a ≠ 13 := by omega
  have h14 : a ≠ 14 := by omega
  simp only [networkParserInitializedState, h5, h8, h13, h14, ↓reduceIte]

private theorem networkParser_cost_absorb (start finish bytes words S W : ℕ)
    (hs : 0 < S) (hw : 0 < W)
    (ht : finish ≤ start + 51 + 2 * bytes + 2000 * words * W)
    (hb : bytes ≤ 32 * S) (hr : words ≤ 7 * S) :
    finish ≤ start + 15000 * S * W := by
  have hwords := Nat.mul_le_mul_right W (Nat.mul_le_mul_left 2000 hr)
  have hSW := Nat.le_mul_of_pos_right S hw
  have hpos := Nat.mul_pos hs hw
  nlinarith only [ht, hb, hwords, hSW, hpos]

/-- Actual initialization plus all network records; the input is explicitly the source layer bytes.
The preceding problem-header parser is a separate executable prefix, not an implicit input rewrite. -/
theorem machineSteps_networkParser_network (programTail : Program) (oracle : Oracle)
    (frame : MachineState) (Φ : Network) (m : ℕ) (rest : List Bool) :
    ∃ result,
      machineSteps (networkParserPrefix ++ programTail) oracle (4 + Φ.layers.parserSteps 1)
        (networkParserInputState { frame with input := Φ.layers.encode ++ rest }) = some result ∧
      result.pc = 45 ∧ result.halted = false ∧ ParserNetworkData frame result Φ rest ∧
      result.elapsed ≤ frame.elapsed + 15000 * Φ.S m * wordLength (64 * Φ.S m) := by
  let sourceFrame := { frame with input := Φ.layers.encode ++ rest }
  let initialized := networkParserInitializedState sourceFrame
  have hS := Φ.S_pos m
  have hrecords := Φ.parameterWords_length_le_S m
  have hbytes := Φ.layers_encode_length_le_S m
  have hdepth := depth_le_size Φ m
  have hwidth := width_le_size Φ m
  have hcapRecord : 32 + Φ.layers.parameterWords.length ≤ 64 * Φ.S m := by omega
  have hcapDepth : initialized.memory 13 + Φ.layers.depth ≤ 64 * Φ.S m := by
    change 0 + Φ.depth ≤ _
    omega
  have hcapWidth : max (initialized.memory 14) Φ.layers.maxWidth ≤ 64 * Φ.S m := by
    change max 1 Φ.maxWidth ≤ _
    exact max_le (by omega) (by omega)
  obtain ⟨result, hrun, hpc, hh, hdata, htime⟩ :=
    machineSteps_networkParser_layers Φ.layers programTail oracle initialized 32 le_rfl rest
      (64 * Φ.S m) (by change ((1 : ℕ+) : ℕ) ≤ 1; simp only [PNat.val_ofNat, Nat.le_refl]) hcapRecord hcapDepth hcapWidth
  have hentry : parserHeaderInput initialized 32 (Φ.layers.encode ++ rest) = initialized :=
    parserHeaderInput_eq_self initialized 32 _ rfl rfl rfl rfl rfl
  rw [hentry] at hrun
  change machineSteps (networkParserPrefix ++ programTail) oracle (Φ.layers.parserSteps 1)
    initialized = some result at hrun
  refine ⟨result, ?_, hpc, hh, ?_, ?_⟩
  · rw [machineSteps_add, machineSteps_networkParser_initialize, Option.bind_some]
    exact hrun
  · constructor
    · exact hdata.pointer
    · exact hdata.one
    · have h := hdata.depth
      change result.memory 13 = 0 + Φ.depth at h
      simpa only [Nat.zero_add] using h
    · have h := hdata.maxWidth
      change result.memory 14 = max 1 Φ.maxWidth at h
      rwa [max_eq_right Φ.one_le_maxWidth] at h
    · intro a ha
      rw [hdata.memory a ha]
      apply storeWordsMemory_congr_at
      exact initialized_memory_outside sourceFrame a ha
    · exact hdata.input
    · exact hdata.answer
    · exact hdata.output
    · exact hdata.query
    · exact hdata.history
  · change result.elapsed ≤ frame.elapsed + 51 + 2 * Φ.layers.encode.length +
      2000 * Φ.layers.parameterWords.length * wordLength (64 * Φ.S m) at htime
    exact networkParser_cost_absorb frame.elapsed result.elapsed Φ.layers.encode.length
      Φ.layers.parameterWords.length (Φ.S m) (wordLength (64 * Φ.S m)) hS
      (wordLength_pos _) htime hbytes hrecords

/-- Actual complete parser instruction count is linear in the source resource parameter. -/
theorem networkParser_steps_le_S (Φ : Network) (m : ℕ) :
    4 + Φ.layers.parserSteps 1 ≤ 53 * Φ.S m := by
  have hs := Φ.S_pos m
  have hp := Φ.layers.parserSteps_le_record 1
  have hr := Φ.parameterWords_length_le_S m
  omega

/-- Every indexed heap cell is the corresponding exact source-record word. -/
theorem ParserNetworkData.get {frame result : MachineState} {Φ : Network} {rest : List Bool}
    (h : ParserNetworkData frame result Φ rest) (i : Fin Φ.layers.parameterWords.length) :
    result.memory (32 + i.val) = Φ.layers.parameterWords[i.val] := by
  rw [h.memory _ (Or.inr (by omega)), storeWordsMemory_get]

theorem ParserNetworkData.outside {frame result : MachineState} {Φ : Network} {rest : List Bool}
    (h : ParserNetworkData frame result Φ rest) (a : ℕ) (hc : a < 4 ∨ 15 < a)
    (ha : a < 32 ∨ 32 + Φ.layers.parameterWords.length ≤ a) : result.memory a = frame.memory a := by
  rw [h.memory a hc, storeWordsMemory_outside frame.memory 32 _ a ha]

/-- In particular the already parsed problem-header registers are retained verbatim. -/
theorem ParserNetworkData.header {frame result : MachineState} {Φ : Network} {rest : List Bool}
    (h : ParserNetworkData frame result Φ rest) (a : Fin 4) : result.memory a = frame.memory a :=
  h.outside a (Or.inl a.isLt) (Or.inl (by omega))

end Autoformalization.ReLUQuadrature
