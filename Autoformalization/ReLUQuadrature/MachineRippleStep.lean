module

public import Autoformalization.ReLUQuadrature.MachineRippleSteps

/-! One actual iteration of the closed ripple circuit generator, without a whole-word loop claim. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def rippleScratch : List ℕ := [4,5,6,7,8,9,10,11,12,14,21,24,25,26,27,28,29]

/-- Exact RAM state after the contiguous gate records and the final sum-reference store. -/
def rippleIterationMemory (s : MachineState) (i : ℕ) : ℕ :=
  if i = s.memory 6 - 1 then s.memory 8 + 13 else
    storeWordsMemory s.memory (s.memory 12) (rippleIterationWords s) i

structure RippleIterationPost (before after : MachineState) : Prop where
  pc_eq : after.pc = 1
  halted_eq : after.halted = false
  left_eq : after.memory 4 = before.memory 4 - 1
  right_eq : after.memory 5 = before.memory 5 - 1
  sum_pointer_eq : after.memory 6 = before.memory 6 - 1
  count_eq : after.memory 7 = before.memory 7 - 1
  wire_eq : after.memory 8 = before.memory 8 + 16
  pointer_eq : after.memory 12 = before.memory 12 + 48
  one_eq : after.memory 14 = 1
  carry_eq : after.memory 21 = before.memory 8 + 15
  decrement_eq : after.memory 22 = 1
  left_input_eq : after.memory 24 = before.memory (before.memory 4 - 1)
  right_input_eq : after.memory 25 = before.memory (before.memory 5 - 1)
  carry_input_eq : after.memory 26 = before.memory 21
  base_eq : after.memory 27 = before.memory 8
  sum_eq : after.memory 28 = before.memory 8 + 13
  carry_output_eq : after.memory 29 = before.memory 8 + 15
  input_eq : after.input = before.input
  answer_eq : after.answer = before.answer
  output_eq : after.outputRev = before.outputRev
  query_eq : after.queryRev = before.queryRev
  history_eq : after.queriesRev = before.queriesRev
  memory_eq : ∀ i, i ∉ rippleScratch → after.memory i = rippleIterationMemory before i

/-- The full-adder body preserves every control cell below the heap outside its own scratch set. -/
theorem rippleFullAdder_memory_below {s body : MachineState}
    (h : FullAdderTemplatePost (ripplePrepareResult s) body) (hheap : 32 ≤ s.memory 12)
    (i : ℕ) (hi : i < 32) (h8 : i ≠ 8) (h9 : i ≠ 9) (h10 : i ≠ 10) (h11 : i ≠ 11)
    (h12 : i ≠ 12) (h14 : i ≠ 14) (h27 : i ≠ 27) (h28 : i ≠ 28) (h29 : i ≠ 29) :
    body.memory i = (ripplePrepareResult s).memory i := by
  rw [h.memory_eq i h8 h9 h10 h11 h12 h14 h27 h28 h29]
  apply storeWordsMemory_outside
  left
  have hp : (ripplePrepareResult s).memory 12 = s.memory 12 := by
    simp [ripplePrepareResult, MachineState.write]
  rw [hp]
  omega

/-- Combining the full-adder result and real footer gives the complete iteration frame. -/
theorem rippleFooterResult_post (s body : MachineState) (elapsed : ℕ)
    (h : FullAdderTemplatePost (ripplePrepareResult s) body)
    (hheap : 32 ≤ s.memory 12) (hsum : 33 ≤ s.memory 6) (hone : s.memory 22 = 1) :
    RippleIterationPost s (rippleFooterResult (body.relocate 8 elapsed)) := by
  have hcontrol (i : ℕ) (hi : i ∈ [4,5,6,7,22,24,25,26]) :
      body.memory i = (ripplePrepareResult s).memory i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact rippleFullAdder_memory_below h hheap _ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hb4 : body.memory 4 = s.memory 4 - 1 := by simpa [ripplePrepareResult, MachineState.write] using hcontrol 4 (by simp)
  have hb5 : body.memory 5 = s.memory 5 - 1 := by simpa [ripplePrepareResult, MachineState.write] using hcontrol 5 (by simp)
  have hb6 : body.memory 6 = s.memory 6 - 1 := by simpa [ripplePrepareResult, MachineState.write] using hcontrol 6 (by simp)
  have hb7 : body.memory 7 = s.memory 7 := by simpa [ripplePrepareResult, MachineState.write] using hcontrol 7 (by simp)
  have hb22 : body.memory 22 = 1 := by simpa [ripplePrepareResult, MachineState.write, hone] using hcontrol 22 (by simp)
  have hb24 : body.memory 24 = s.memory (s.memory 4 - 1) := by simpa [ripplePrepareResult, MachineState.write] using hcontrol 24 (by simp)
  have hb25 : body.memory 25 = s.memory (s.memory 5 - 1) := by simpa [ripplePrepareResult, MachineState.write] using hcontrol 25 (by simp)
  have hb26 : body.memory 26 = s.memory 21 := by simpa [ripplePrepareResult, MachineState.write] using hcontrol 26 (by simp)
  have hb8 : body.memory 8 = s.memory 8 + 16 := by simpa [ripplePrepareResult, MachineState.write] using h.wire_eq
  have hb12 : body.memory 12 = s.memory 12 + 48 := by simpa [ripplePrepareResult, MachineState.write] using h.pointer_eq
  have hb27 : body.memory 27 = s.memory 8 := by simpa [ripplePrepareResult, MachineState.write] using h.base_eq
  have hb28 : body.memory 28 = s.memory 8 + 13 := by simpa [ripplePrepareResult, MachineState.write] using h.sum_eq
  have hb29 : body.memory 29 = s.memory 8 + 15 := by simpa [ripplePrepareResult, MachineState.write] using h.carry_eq
  have hsmall (i : ℕ) (hi : i < 32) : i ≠ s.memory 6 - 1 := by omega
  refine ⟨rfl, h.halted_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    h.input_eq, h.answer_eq, h.output_eq, h.query_eq, h.history_eq, ?_⟩
  all_goals try { simp [rippleFooterResult, MachineState.relocate, MachineState.write,
    hsmall, hb4, hb5, hb6, hb7, hb8, hb12, h.one_eq, hb22, hb24, hb25, hb26, hb27, hb28, hb29] }
  intro i hi
  simp only [rippleScratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
  rcases hi with ⟨h4,h5,h6,h7,h8,h9,h10,h11,h12,h14,h21,h24,h25,h26,h27,h28,h29⟩
  simp only [rippleFooterResult, MachineState.relocate, MachineState.write, h7, h21, ↓reduceIte, hb6, hb28]
  unfold rippleIterationMemory
  split
  · rfl
  · rw [h.memory_eq i h8 h9 h10 h11 h12 h14 h27 h28 h29, ripplePrepareResult_words]
    have hp : (ripplePrepareResult s).memory 12 = s.memory 12 := by simp [ripplePrepareResult, MachineState.write]
    rw [hp]
    apply storeWordsMemory_congr_at
    exact ripplePrepareResult_memory s i h4 h5 h6 h24 h25 h26

/-- If the separate sum cell avoids the new record interval, every generated record word is retained. -/
theorem RippleIterationPost.heap {s result : MachineState} (h : RippleIterationPost s result)
    (hheap : 32 ≤ s.memory 12)
    (hdisjoint : s.memory 6 - 1 < s.memory 12 ∨ s.memory 12 + 48 ≤ s.memory 6 - 1)
    (i : Fin (rippleIterationWords s).length) :
    result.memory (s.memory 12 + i.val) = (rippleIterationWords s)[i.val] := by
  have hi : i.val < 48 := by simpa only [rippleIterationWords_length] using i.isLt
  have hn : s.memory 12 + i.val ∉ rippleScratch := by
    simp only [rippleScratch, List.mem_cons, List.not_mem_nil, or_false, not_or]
    omega
  rw [h.memory_eq _ hn]
  have ha : s.memory 12 + i.val ≠ s.memory 6 - 1 := by omega
  simp only [rippleIterationMemory, ha, ↓reduceIte]
  exact storeWordsMemory_get _ _ _ i

/-- One positive iteration uses actual loaded references, a relocated full-adder block and the real footer. -/
theorem machineSteps_ripple_iteration (tail : Program) (oracle : Oracle) (s : MachineState) (cap : ℕ)
    (hpc : s.pc = 1) (hrun : s.halted = false) (hone : s.memory 22 = 1)
    (hcount : 0 < s.memory 7) (hcountCap : s.memory 7 ≤ cap)
    (hleft : 33 ≤ s.memory 4 ∧ s.memory 4 ≤ cap)
    (hright : 33 ≤ s.memory 5 ∧ s.memory 5 ≤ cap)
    (hsum : 33 ≤ s.memory 6 ∧ s.memory 6 ≤ cap)
    (hheap : 32 ≤ s.memory 12) (hheapCap : s.memory 12 + 48 ≤ cap)
    (hwire : s.memory 8 + 16 ≤ cap)
    (hL : s.memory (s.memory 4 - 1) ≤ cap) (hR : s.memory (s.memory 5 - 1) ≤ cap)
    (hcarry : s.memory 21 ≤ cap)
    (hdisjoint : s.memory 6 - 1 < s.memory 12 ∨ s.memory 12 + 48 ≤ s.memory 6 - 1) :
    ∃ result, machineSteps (rippleMachinePrefix ++ tail) oracle 194 s = some result ∧
      RippleIterationPost s result ∧ result.elapsed ≤ s.elapsed + 20000 * wordLength cap ∧
      ∀ i : Fin (rippleIterationWords s).length,
        result.memory (s.memory 12 + i.val) = (rippleIterationWords s)[i.val] := by
  let prepared := ripplePrepareResult s
  let localFrame := { prepared with pc := 0, elapsed := 0 }
  have hlHeap : 32 ≤ localFrame.memory 12 := by
    simpa [localFrame, prepared, ripplePrepareResult, MachineState.write] using hheap
  have hlHeapCap : localFrame.memory 12 + 48 ≤ cap := by
    simpa [localFrame, prepared, ripplePrepareResult, MachineState.write] using hheapCap
  have hlWire : localFrame.memory 8 + 16 ≤ cap := by
    simpa [localFrame, prepared, ripplePrepareResult, MachineState.write] using hwire
  have hlInputs : ∀ i : Fin 3, localFrame.memory (24 + i.val) ≤ cap := by
    intro i
    fin_cases i <;> simpa [localFrame, prepared, ripplePrepareResult, MachineState.write] using (by assumption : _ ≤ cap)
  obtain ⟨body, hbRun, hbPost, hbCost⟩ := machineSteps_fullAdderTemplate [] oracle localFrame cap rfl hrun
    hlHeap hlHeapCap hlWire hlInputs
  simp only [List.append_nil] at hbRun
  have hpost : FullAdderTemplatePost prepared body := rippleFullAdderPost_reset_source 0 0 hbPost
  obtain ⟨bodyTime, hbody, hbodyCost⟩ := machineSteps_relocate rippleMachineHeader fullAdderTemplatePrefix
    (rippleMachineFooter ++ tail) 8 rfl oracle 183 localFrame body hbRun prepared.elapsed
  have hentry : localFrame.relocate 8 prepared.elapsed = prepared := rfl
  rw [hentry] at hbody
  let actualBody := body.relocate 8 bodyTime
  have hcontrol (i : ℕ) (hi : i ∈ [6,7,22]) : actualBody.memory i = prepared.memory i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      exact rippleFullAdder_memory_below hpost hheap _ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ha6 : actualBody.memory 6 = s.memory 6 - 1 := by
    simpa [prepared, ripplePrepareResult, MachineState.write] using hcontrol 6 (by simp)
  have ha7 : actualBody.memory 7 = s.memory 7 := by
    simpa [prepared, ripplePrepareResult, MachineState.write] using hcontrol 7 (by simp)
  have ha22 : actualBody.memory 22 = 1 := by
    simpa [prepared, ripplePrepareResult, MachineState.write, hone] using hcontrol 22 (by simp)
  have ha28 : actualBody.memory 28 = s.memory 8 + 13 := by
    simpa [actualBody, MachineState.relocate, localFrame, prepared, ripplePrepareResult, MachineState.write] using hpost.sum_eq
  have ha29 : actualBody.memory 29 = s.memory 8 + 15 := by
    simpa [actualBody, MachineState.relocate, localFrame, prepared, ripplePrepareResult, MachineState.write] using hpost.carry_eq
  let pre := rippleMachineHeader ++ relocateProgram 8 fullAdderTemplatePrefix
  have hp : pre.length = 191 := by simp [pre, rippleMachineHeader, fullAdderTemplatePrefix_length]
  have hfooter := machineSteps_ripple_footer pre tail hp oracle actualBody
    (by simp [actualBody, MachineState.relocate, hpost.pc_eq]) hpost.halted_eq ha22 (by rw [ha6]; omega)
  have hresult := rippleFooterResult_post s body bodyTime hpost hheap hsum.1 hone
  refine ⟨rippleFooterResult actualBody, ?_, hresult, ?_, hresult.heap hheap hdisjoint⟩
  · have hprep := machineSteps_ripple_prepare
      (relocateProgram 8 fullAdderTemplatePrefix ++ rippleMachineFooter ++ tail) oracle s hpc hrun (by omega) hone hleft.1 hright.1
    have hprep' : machineSteps (rippleMachinePrefix ++ tail) oracle 7 s = some prepared := by
      simpa only [rippleMachinePrefix, List.append_assoc] using hprep
    have hbody' : machineSteps (rippleMachinePrefix ++ tail) oracle 183 prepared = some actualBody := by
      simpa only [rippleMachinePrefix, List.append_assoc] using hbody
    change machineSteps (rippleMachinePrefix ++ tail) oracle (7 + (183 + 4)) s = _
    rw [machineSteps_add, hprep', Option.bind_some, machineSteps_add, hbody', Option.bind_some]
    exact hfooter
  · have hcPrep := ripplePrepareCost_le s cap hcountCap hleft.2 hright.2 hsum.2 hL hR hcarry
    have hcFooter := rippleFooterCost_le actualBody cap (by rw [ha6]; omega)
      (by rw [ha28]; omega) (by rw [ha29]; omega) (by rw [ha7]; exact hcountCap)
    have hwPos := wordLength_pos cap
    change body.elapsed ≤ 0 + 13000 * wordLength cap at hbCost
    change bodyTime + 0 ≤ prepared.elapsed + body.elapsed + 183 * (3 * wordLength 8) at hbodyCost
    norm_num only [show wordLength 8 = 4 from rfl] at hbodyCost
    change bodyTime ≤ s.elapsed + ripplePrepareCost s + body.elapsed + 2196 at hbodyCost
    change bodyTime + rippleFooterCost actualBody ≤ s.elapsed + 20000 * wordLength cap
    omega

/-- With source-typed actual input references, the generated words are the true full-adder splice suffix. -/
theorem rippleIterationWords_splice {m n : ℕ} (base : GateChain m n) (wiring : Fin 3 → Fin n)
    (s : MachineState) (hw : s.memory 8 = n)
    (hi : ∀ i : Fin 3, ![s.memory (s.memory 4 - 1), s.memory (s.memory 5 - 1), s.memory 21] i = (wiring i).val) :
    base.ramWords ++ rippleIterationWords s = (base.splice BooleanCircuit.fullAdder.chain wiring).1.ramWords := by
  rw [← ripplePrepareResult_words]
  apply fullAdderTemplateWords_splice base wiring (ripplePrepareResult s)
  · simpa [ripplePrepareResult, MachineState.write] using hw
  · intro i
    fin_cases i
    · simpa [ripplePrepareResult, MachineState.write] using hi 0
    · simpa [ripplePrepareResult, MachineState.write] using hi 1
    · simpa [ripplePrepareResult, MachineState.write] using hi 2

/-- The retained sum and carry registers refer to the actual source full-adder output wires. -/
theorem RippleIterationPost.splice_outputs {m n : ℕ} (base : GateChain m n) (wiring : Fin 3 → Fin n)
    {s result : MachineState} (h : RippleIterationPost s result) (hw : s.memory 8 = n) :
    result.memory 28 = ((base.splice BooleanCircuit.fullAdder.chain wiring).2
      (BooleanCircuit.fullAdder.outputs 0)).val ∧
    result.memory 21 = ((base.splice BooleanCircuit.fullAdder.chain wiring).2
      (BooleanCircuit.fullAdder.outputs 1)).val := by
  rw [h.sum_eq, h.carry_eq, hw, GateChain.splice_wire_val, GateChain.splice_wire_val]
  simp [BooleanCircuit.fullAdder, spliceWireIndex]

end Autoformalization.ReLUQuadrature
