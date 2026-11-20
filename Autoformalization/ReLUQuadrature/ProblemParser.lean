module

public import Autoformalization.ReLUQuadrature.NetworkParserComplete
public import Autoformalization.ReLUQuadrature.MachineBlockExecution

import Mathlib.Tactic.Linarith

/-! The actual source problem header followed by the relocated fixed network parser. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- One closed prefix consumes the exact source problem encoding, with continuation at PC49. -/
def problemParserPrefix : Program := headerInstructions ++ relocateProgram 4 networkParserPrefix

theorem problemParserPrefix_length : problemParserPrefix.length = 49 := rfl

/-- Relocation changes only control position and elapsed time, preserving all parsed data. -/
theorem ParserNetworkData.relocate {frame result : MachineState} {Φ : Network} {rest : List Bool}
    (h : ParserNetworkData frame result Φ rest) (offset elapsed : ℕ) :
    ParserNetworkData frame (result.relocate offset elapsed) Φ rest :=
  ⟨h.pointer, h.one, h.depth, h.maxWidth, h.memory, h.input, h.answer, h.output, h.query, h.history⟩

private theorem problemParser_cost_absorb (elapsed parsed header steps S W : ℕ)
    (hs : 0 < S) (hw : 0 < W) (hr : elapsed ≤ parsed + 9 * steps)
    (hp : parsed ≤ header + 15000 * S * W) (hh : header ≤ 40 * W) (hn : steps ≤ 53 * S) :
    elapsed ≤ 16000 * S * W := by
  have hSW := Nat.le_mul_of_pos_right S hw
  have hWS := Nat.le_mul_of_pos_left W hs
  nlinarith only [hr, hp, hh, hn, hSW, hWS]

/-- Actual complete source-input parsing, including every header bit and all relocation charges. -/
theorem machineSteps_problemParser (programTail : Program) (oracle : Oracle)
    (Φ : Network) (m k : ℕ) (hk : k ≤ m) :
    ∃ result,
      machineSteps (problemParserPrefix ++ programTail) oracle (8 + Φ.layers.parserSteps 1)
        (initialState (problemEncoding Φ m k)) = some result ∧
      result.pc = 49 ∧ result.halted = false ∧
      ParserNetworkData (headerOutputState (initialState []) m k Φ.p Φ.f.val Φ.layers.encode) result Φ [] ∧
      result.memory 0 = m ∧ result.memory 1 = k ∧ result.memory 2 = (Φ.p : ℕ) ∧
      result.memory 3 = Φ.f.val ∧
      result.elapsed ≤ 16000 * Φ.S m * wordLength (64 * Φ.S m) := by
  let header := headerOutputState (initialState []) m k Φ.p Φ.f.val Φ.layers.encode
  let start := networkParserInputState { header with input := Φ.layers.encode }
  obtain ⟨parsed, hparse, hpc, hhalt, hdata, htime⟩ :=
    machineSteps_networkParser_network [] oracle header Φ m []
  simp only [List.append_nil] at hparse
  change machineSteps networkParserPrefix oracle (4 + Φ.layers.parserSteps 1) start = some parsed at hparse
  obtain ⟨elapsed, hrel, hcost⟩ := machineSteps_relocate headerInstructions networkParserPrefix programTail
    4 rfl oracle (4 + Φ.layers.parserSteps 1) start parsed hparse header.elapsed
  have hentry : start.relocate 4 header.elapsed = header := by rfl
  rw [hentry] at hrel
  let result := parsed.relocate 4 elapsed
  have hnetwork : machineSteps (problemParserPrefix ++ programTail) oracle
      (4 + Φ.layers.parserSteps 1) header = some result := by
    simpa only [problemParserPrefix, List.append_assoc] using hrel
  have hheader : machineSteps (problemParserPrefix ++ programTail) oracle 4
      (initialState (problemEncoding Φ m k)) = some header := by
    simpa only [problemParserPrefix, List.append_assoc, header] using
      machineSteps_problemHeader (relocateProgram 4 networkParserPrefix ++ programTail) oracle Φ m k
  have hresult : ParserNetworkData header result Φ [] := hdata.relocate 4 elapsed
  refine ⟨result, ?_, ?_, hhalt, hresult,
    (hresult.header ⟨0, by decide⟩).trans rfl,
    (hresult.header ⟨1, by decide⟩).trans rfl,
    (hresult.header ⟨2, by decide⟩).trans rfl,
    (hresult.header ⟨3, by decide⟩).trans rfl, ?_⟩
  · rw [show 8 + Φ.layers.parserSteps 1 = 4 + (4 + Φ.layers.parserSteps 1) by omega,
      machineSteps_add, hheader, Option.bind_some]
    exact hnetwork
  · change 4 + parsed.pc = 49
    rw [hpc]
  · have hrelcost : elapsed ≤ parsed.elapsed + 9 * (4 + Φ.layers.parserSteps 1) := by
      change elapsed + header.elapsed ≤ header.elapsed + parsed.elapsed +
        (4 + Φ.layers.parserSteps 1) * (3 * wordLength 4) at hcost
      have hw4 : wordLength 4 = 3 := rfl
      rw [hw4] at hcost
      omega
    have hh : header.elapsed ≤ 40 * wordLength (Φ.S m) := by
      simpa only [header, headerOutputState, initialState, Nat.zero_add] using problemHeader_cost_le Φ m k hk
    have hmono := wordLength_mono (show Φ.S m ≤ 64 * Φ.S m by omega)
    have hh' := hh.trans (Nat.mul_le_mul_left 40 hmono)
    exact problemParser_cost_absorb elapsed parsed.elapsed header.elapsed (4 + Φ.layers.parserSteps 1)
      (Φ.S m) (wordLength (64 * Φ.S m)) (Φ.S_pos m) (wordLength_pos _) hrelcost htime hh'
      (networkParser_steps_le_S Φ m)

/-- The full problem-header plus network-parser instruction count is linear in S. -/
theorem problemParser_steps_le_S (Φ : Network) (m : ℕ) :
    8 + Φ.layers.parserSteps 1 ≤ 57 * Φ.S m := by
  have hs := Φ.S_pos m
  have hn := networkParser_steps_le_S Φ m
  omega

end Autoformalization.ReLUQuadrature
