module

public import Autoformalization.ReLUQuadrature.MachineAddWordsSteps

/-! Actual generation of the exact source word adder: false carry gate followed by ripple cells. -/

public section
namespace Autoformalization.ReLUQuadrature

structure AddWordsPost (before after : MachineState) (B L R O G n : ℕ)
    (left right : Fin B → ℕ) : Prop where
  pc_eq : after.pc = 207
  halted_eq : after.halted = false
  left_eq : after.memory 4 = L
  right_eq : after.memory 5 = R
  sum_pointer_eq : after.memory 6 = O
  count_eq : after.memory 7 = 0
  wire_eq : after.memory 8 = n+1+16*B
  pointer_eq : after.memory 12 = G+3+48*B
  carry_eq : after.memory 21 = rippleCarryIndex B (n+1) n
  decrement_eq : after.memory 22 = 1
  records_eq : ∀ i (hi : i < ([0,0,0]++rippleWordRecords B (n+1) left right n).length),
    after.memory (G+i) = ([0,0,0]++rippleWordRecords B (n+1) left right n)[i]
  sums_eq : ∀ i : Fin B, after.memory (O+i.val) = n+1+16*(B-1-i.val)+13
  input_eq : after.input = before.input
  answer_eq : after.answer = before.answer
  output_eq : after.outputRev = before.outputRev
  query_eq : after.queryRev = before.queryRev
  history_eq : after.queriesRev = before.queriesRev
  memory_eq : ∀ i, i ∉ rippleLoopScratch → (i < G ∨ G+3+48*B ≤ i) →
    (i < O ∨ O+B ≤ i) → after.memory i = before.memory i

/-- Both the false gate and the whole ripple are emitted by the actual fixed prefix. -/
theorem machineSteps_addWords (tail : Program) (oracle : Oracle)
    (B L R O G n cap : ℕ) (left right : Fin B → ℕ) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (h4 : s.memory 4 = L+B) (h5 : s.memory 5 = R+B) (h6 : s.memory 6 = O+B)
    (h7 : s.memory 7 = B) (h8 : s.memory 8 = n) (h12 : s.memory 12 = G)
    (hL : 32 ≤ L) (hR : 32 ≤ R) (hO : 32 ≤ O) (hG : 32 ≤ G)
    (hLG : L+B ≤ G) (hRG : R+B ≤ G) (hOG : O+B ≤ G)
    (hOL : O+B ≤ L ∨ L+B ≤ O) (hOR : O+B ≤ R ∨ R+B ≤ O)
    (hGC : G+3+48*B ≤ cap) (hnC : n+1+16*B ≤ cap)
    (hleft : ∀ i : Fin B, s.memory (L+i.val) = left i)
    (hright : ∀ i : Fin B, s.memory (R+i.val) = right i)
    (hleftC : ∀ i, left i ≤ cap) (hrightC : ∀ i, right i ≤ cap) :
    ∃ result, machineSteps (addWordsMachinePrefix++tail) oracle (194*B+14) s = some result ∧
      AddWordsPost s result B L R O G n left right ∧
      result.elapsed ≤ s.elapsed+23000*(B+1)*wordLength cap := by
  obtain ⟨carry, hcRun, hcpc, hch, hc8, hc12, hc21, hci, hca, hco, hcq, hchist, hcmem, hcCost⟩ :=
    machineSteps_addWords_carry tail oracle s cap hpc hh (by rw [h12]; exact hG)
      (by rw [h12]; omega) (by rw [h8]; omega)
  have cm (i : ℕ) (hi : i ∉ addWordsCarryScratch) (ha : i < G ∨ G+3 ≤ i) :
      carry.memory i = s.memory i := by
    rw [hcmem i hi, h12, storeWordsMemory_outside _ _ _ _ (by simpa using ha)]
  let frame := {carry with pc := 0}
  have c4 : frame.memory 4 = L+B := (cm 4 (by decide) (Or.inl (by omega))).trans h4
  have c5 : frame.memory 5 = R+B := (cm 5 (by decide) (Or.inl (by omega))).trans h5
  have c6 : frame.memory 6 = O+B := (cm 6 (by decide) (Or.inl (by omega))).trans h6
  have c7 : frame.memory 7 = B := (cm 7 (by decide) (Or.inl (by omega))).trans h7
  have c8 : frame.memory 8 = n+1 := hc8.trans (congrArg (·+1) h8)
  have c12 : frame.memory 12 = G+3 := hc12.trans (congrArg (·+3) h12)
  have c21 : frame.memory 21 = n := hc21.trans h8
  have cLeft (i : Fin B) : frame.memory (L+i.val) = left i := by
    rw [show frame.memory (L+i.val) = s.memory (L+i.val) from cm _
      (not_mem_addWordsCarryScratch _ (not_mem_rippleLoopScratch _ (by omega))) (Or.inl (by omega))]
    exact hleft i
  have cRight (i : Fin B) : frame.memory (R+i.val) = right i := by
    rw [show frame.memory (R+i.val) = s.memory (R+i.val) from cm _
      (not_mem_addWordsCarryScratch _ (not_mem_rippleLoopScratch _ (by omega))) (Or.inl (by omega))]
    exact hright i
  obtain ⟨ripple, hr, hp, ht⟩ := machineSteps_ripple_loop [] oracle B L R O (G+3) (n+1) cap
    left right n frame rfl hch c4 c5 c6 c7 c8 c12 c21 hL hR hO (by omega)
    (by omega) (by omega) (by omega) hOL hOR hGC hnC cLeft cRight hleftC hrightC (by omega)
  simp only [List.append_nil] at hr
  let pre := addWordsSetupInstructions ++ relocateProgram 5 appendGatePrefix
  have plen : pre.length = 12 := by decide
  obtain ⟨elapsed, hRun, hCost⟩ := machineSteps_relocate pre rippleMachinePrefix tail 12 plen
    oracle (194*B+2) frame ripple hr carry.elapsed
  have entry : frame.relocate 12 carry.elapsed = carry := by
    change {carry with pc := 12} = carry
    rw [← hcpc]
  rw [entry] at hRun
  change machineSteps (addWordsMachinePrefix++tail) oracle (194*B+2) carry =
    some (ripple.relocate 12 elapsed) at hRun
  refine ⟨ripple.relocate 12 elapsed, ?_, ?_, ?_⟩
  · have hfuel : 194*B+14 = 12+(194*B+2) := by omega
    rw [hfuel, machineSteps_add, hcRun, Option.bind_some]
    exact hRun
  · refine ⟨?_, hp.halted_eq, hp.left_eq, hp.right_eq, hp.sum_pointer_eq, hp.count_eq,
      hp.wire_eq, hp.pointer_eq, hp.carry_eq, hp.decrement_eq, ?_, hp.sums_eq,
      hp.input_eq.trans hci, hp.answer_eq.trans hca, hp.output_eq.trans hco,
      hp.query_eq.trans hcq, hp.history_eq.trans hchist, ?_⟩
    · change 12+ripple.pc=207
      rw [hp.pc_eq]
    · intro i hi
      change ripple.memory (G+i) = _
      by_cases hlow : i < 3
      · rw [List.getElem_append_left hlow]
        rw [hp.memory_eq _ (not_mem_rippleLoopScratch _ (by omega)) (Or.inl (by omega)) (Or.inr (by omega))]
        change carry.memory (G+i) = _
        rw [hcmem _ (not_mem_addWordsCarryScratch _ (not_mem_rippleLoopScratch _ (by omega))), h12]
        exact storeWordsMemory_get s.memory G [0,0,0] ⟨i,hlow⟩
      · rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
        have hib : i-3 < (rippleWordRecords B (n+1) left right n).length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hi
          omega
        have he := hp.records_eq (i-3) hib
        have ha : G+3+(i-3)=G+i := by omega
        rw [ha] at he
        exact he
    · intro i hi hrec hout
      change ripple.memory i = _
      rw [hp.memory_eq i hi (by omega) hout]
      exact cm i (not_mem_addWordsCarryScratch i hi) (by omega)
  · have hw := wordLength_pos cap
    change elapsed+carry.elapsed ≤ carry.elapsed+ripple.elapsed+(194*B+2)*(3*wordLength 12) at hCost
    change ripple.elapsed ≤ carry.elapsed+20000*B*wordLength cap+27 at ht
    change elapsed ≤ _
    have hBW := Nat.le_mul_of_pos_right B hw
    norm_num [wordLength] at hCost
    nlinarith only [hCost, ht, hcCost, hw, hBW]

/-- Actual source records and all dependent output references for arbitrary typed base and wiring. -/
theorem machineSteps_addWords_splice (tail : Program) (oracle : Oracle) {m n : ℕ}
    (base : GateChain m n) (B L R O G cap : ℕ) (wiring : Fin (B+B) → Fin n) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (h4 : s.memory 4 = L+B) (h5 : s.memory 5 = R+B) (h6 : s.memory 6 = O+B)
    (h7 : s.memory 7 = B) (h8 : s.memory 8 = n) (h12 : s.memory 12 = G)
    (hL : 32 ≤ L) (hR : 32 ≤ R) (hO : 32 ≤ O) (hG : 32 ≤ G)
    (hLG : L+B ≤ G) (hRG : R+B ≤ G) (hOG : O+B ≤ G)
    (hOL : O+B ≤ L ∨ L+B ≤ O) (hOR : O+B ≤ R ∨ R+B ≤ O)
    (hGC : G+3+48*B ≤ cap) (hnC : n+1+16*B ≤ cap)
    (hleft : ∀ i : Fin B, s.memory (L+i.val) = (wiring (i.castAdd B)).val)
    (hright : ∀ i : Fin B, s.memory (R+i.val) = (wiring (i.natAdd B)).val) :
    ∃ result, machineSteps (addWordsMachinePrefix++tail) oracle (194*B+14) s = some result ∧
      AddWordsPost s result B L R O G n (fun i => (wiring (i.castAdd B)).val)
        (fun i => (wiring (i.natAdd B)).val) ∧
      result.elapsed ≤ s.elapsed+23000*(B+1)*wordLength cap ∧
      (∀ i, i < 3+48*B → ((base.splice (BooleanCircuit.addWords B).chain wiring).1.ramWords)[base.ramWords.length+i]? =
        some (result.memory (G+i))) ∧
      (∀ i : Fin B, result.memory (O+i.val) = ((base.splice (BooleanCircuit.addWords B).chain wiring).2
        ((BooleanCircuit.addWords B).outputs i)).val) := by
  have hv (i : Fin (B+B)) : (wiring i).val ≤ cap := by have h := (wiring i).isLt; omega
  obtain ⟨result, hr, hp, hc⟩ := machineSteps_addWords tail oracle B L R O G n cap
    (fun i => (wiring (i.castAdd B)).val) (fun i => (wiring (i.natAdd B)).val) s
    hpc hh h4 h5 h6 h7 h8 h12 hL hR hO hG hLG hRG hOG hOL hOR hGC hnC hleft hright
    (fun i => hv _) (fun i => hv _)
  refine ⟨result, hr, hp, hc, ?_, ?_⟩
  · intro i hi
    rw [GateChain.splice_addWords_ramWords]
    change (base.ramWords++([0,0,0]++rippleWordRecords B (n+1)
      (fun j => (wiring (j.castAdd B)).val) (fun j => (wiring (j.natAdd B)).val) n))[base.ramWords.length+i]? = _
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    have hib : i < ([0,0,0]++rippleWordRecords B (n+1)
        (fun j => (wiring (j.castAdd B)).val) (fun j => (wiring (j.natAdd B)).val) n).length := by
      simpa only [List.length_append, List.length_cons, List.length_nil, rippleWordRecords_length] using hi
    rw [List.getElem?_eq_getElem hib, hp.records_eq i hib]
  · intro i
    rw [hp.sums_eq, GateChain.splice_addWords_output]

end Autoformalization.ReLUQuadrature
