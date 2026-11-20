module

public import Autoformalization.ReLUQuadrature.MachineMultiplierStepMemory

/-! Actual conditional shift and raw ripple for one existing source multiplier digit. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem machineSteps_multiplierStep (tail : Program) (o : Oracle) (s : MachineState)
    (bit : Bool) (B L T O G v cap : ℕ) (inputs previous : Fin B → ℕ)
    (hp : s.pc=0) (hh : s.halted=false)
    (hLmem : s.memory 19=L) (hBmem : s.memory 20=B) (hTmem : s.memory 23=T)
    (hOmem : s.memory 31=O) (hbit : s.memory 24=bit.toNat)
    (hvmem : s.memory 8=v) (hGmem : s.memory 12=G)
    (hL : 32 ≤ L) (hT : 32 ≤ T) (hO : 32 ≤ O)
    (hLG : L+B ≤ G) (hTG : T+B ≤ G) (hOG : O+B ≤ G)
    (hLT : L+B ≤ T ∨ T+B ≤ L) (hOL : O+B ≤ L ∨ L+B ≤ O)
    (hOT : O+B ≤ T ∨ T+B ≤ O)
    (hGC : G+3+(if bit then 48*B else 0) ≤ cap)
    (hvC : v+1+(if bit then 16*B else 0) ≤ cap)
    (hinputs : ∀ i : Fin B, s.memory (L+i.val)=inputs i)
    (hprevious : ∀ i : Fin B, s.memory (T+i.val)=previous i)
    (hinputsC : ∀ i, inputs i ≤ cap) (hpreviousC : ∀ i, previous i ≤ cap) :
    ∃ result,
      machineSteps (multiplierMachinePrefix++tail) o
        (shiftWordSteps B+1+(if bit then 194*B+9 else 0)) s=some result ∧
      MultiplierStepPost s result bit B L T O G v inputs previous ∧
      result.elapsed ≤ s.elapsed+40000*(B+1)*wordLength cap := by
  let suffix := multiplierDecisionInstructions++multiplierPrepareInstructions++
    relocateProgram 29 rippleMachinePrefix++multiplierSwapInstructions++tail
  obtain ⟨t,htrun,htpc,hth,ht21,ht8,ht12,htout,htgate,hti,hta,hto,htq,hthist,htmem,htcost⟩ :=
    machineSteps_shiftWord_table suffix o s B T v G cap previous hp hh hBmem hTmem hvmem hGmem
      hT hTG (by omega) (by omega) hpreviousC hprevious
  have shiftRun : machineSteps (multiplierMachinePrefix++tail) o (shiftWordSteps B) s=some t := by
    simpa only [suffix,multiplierMachinePrefix,List.append_assoc] using htrun
  have tm (i : ℕ) (hi : i∉multiplierScratch) (hrec : i<G ∨ G+3 ≤ i)
      (hout : i<T ∨ T+B ≤ i) : t.memory i=s.memory i :=
    htmem i (not_mem_multiplierScratch_shift i hi) hout hrec
  have tmeta (i : ℕ) (hi : i∈[19,20,23,24,30,31]) : t.memory i=s.memory i := by
    have hlo : i<32 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
    have hnot : i∉shiftWordScratch := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      simp only [shiftWordScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
      omega
    exact htmem i hnot (Or.inl (by omega)) (Or.inl (by omega))
  have tinput (i : Fin B) : t.memory (L+i.val)=inputs i := by
    rw [tm _ (not_mem_multiplierScratch _ (by omega)) (Or.inl (by omega)) (by omega)]
    exact hinputs i
  have decisionRun : machineSteps (multiplierMachinePrefix++tail) o 1 t=
      some (multiplierDecisionResult t bit) := by
    simpa only [multiplierMachinePrefix,List.append_assoc] using machineSteps_multiplier_decision
      shiftWordPrefix (multiplierPrepareInstructions++relocateProgram 29 rippleMachinePrefix++
        multiplierSwapInstructions++tail) shiftWordPrefix_length o t bit htpc hth
          ((tmeta 24 (by simp)).trans hbit)
  have hK := wordLength_pos cap
  cases bit with
  | false =>
    let result := multiplierDecisionResult t false
    have fm (i : ℕ) (hi : i∉multiplierScratch) (hrec : i<G ∨ G+3+0 ≤ i)
        (hout : i<T ∨ T+B ≤ i) (_ : i<O ∨ O+B ≤ i) : result.memory i=s.memory i :=
      tm i hi (by omega) hout
    refine ⟨result,?_,?_,?_⟩
    · simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero]
      rw [machineSteps_add,shiftRun,Option.bind_some]
      exact decisionRun
    · refine ⟨rfl,hth,?_,?_,?_,?_,?_,htout,tinput,?_,?_,hti,hta,hto,htq,hthist,fm⟩
      · simpa [result,multiplierDecisionResult] using ht8
      · simpa [result,multiplierDecisionResult] using ht12
      · exact (tmeta 23 (by simp)).trans hTmem
      · exact (tmeta 31 (by simp)).trans hOmem
      · intro i hi
        have hi3 : i<3 := by simpa [multiplierRecordWords_length] using hi
        have h := htgate ⟨i,hi3⟩
        change t.memory (G+i)=_
        rw [h]
        change 0=([0,0,0]:List ℕ)[i]
        interval_cases i <;> rfl
      · intro i
        have hi := i.isLt
        apply fm _ _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        simp only [multiplierScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
        omega
      · intro i hi
        obtain ⟨hnot,hlo⟩ := multiplier_metadata_indices i hi
        exact fm i hnot (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    · change t.elapsed+26 ≤ _
      nlinarith only [htcost,hK]
  | true =>
    simp only [↓reduceIte] at hGC hvC
    let decision := multiplierDecisionResult t true
    let prepared := multiplierPrepareResult decision
    let localFrame := {prepared with pc:=0,elapsed:=0}
    have prepareRun : machineSteps (multiplierMachinePrefix++tail) o 4 decision=some prepared := by
      have hlen : (shiftWordPrefix++multiplierDecisionInstructions).length=25 := by
        simp [shiftWordPrefix_length,multiplierDecisionInstructions]
      simpa only [multiplierMachinePrefix,List.append_assoc] using machineSteps_multiplier_prepare
        (shiftWordPrefix++multiplierDecisionInstructions)
        (relocateProgram 29 rippleMachinePrefix++multiplierSwapInstructions++tail) hlen o decision rfl hth
    have lm (i : ℕ) (hi : i∉multiplierScratch) : localFrame.memory i=t.memory i :=
      multiplierPrepareResult_memory decision i hi
    have ll (i : Fin B) : localFrame.memory (L+i.val)=inputs i := by
      rw [lm _ (not_mem_multiplierScratch _ (by omega))]
      exact tinput i
    have lr (i : Fin B) : localFrame.memory (T+i.val)=shiftedWireIndex v previous i := by
      rw [lm _ (not_mem_multiplierScratch _ (by omega))]
      exact htout i
    have shiftedCap (i : Fin B) : shiftedWireIndex v previous i ≤ cap := by
      unfold shiftedWireIndex
      split
      · exact hpreviousC _
      · omega
    obtain ⟨r,hrun,post,rcost⟩ := machineSteps_ripple_loop [] o B L T O (G+3) (v+1) cap
      inputs (shiftedWireIndex v previous) v localFrame rfl hth
      (by simp [localFrame,prepared,multiplierPrepareResult,decision,multiplierDecisionResult,
        MachineState.write,tmeta,hLmem,hBmem])
      (by simp [localFrame,prepared,multiplierPrepareResult,decision,multiplierDecisionResult,
        MachineState.write,tmeta,hTmem,hBmem])
      (by simp [localFrame,prepared,multiplierPrepareResult,decision,multiplierDecisionResult,
        MachineState.write,tmeta,hOmem,hBmem])
      (by simp [localFrame,prepared,multiplierPrepareResult,decision,multiplierDecisionResult,
        MachineState.write,tmeta,hBmem])
      (by simpa [localFrame,prepared,multiplierPrepareResult,decision,multiplierDecisionResult,
        MachineState.write] using ht8)
      (by simpa [localFrame,prepared,multiplierPrepareResult,decision,multiplierDecisionResult,
        MachineState.write] using ht12)
      (by simpa [localFrame,prepared,multiplierPrepareResult,decision,multiplierDecisionResult,
        MachineState.write] using ht21)
      hL hT hO (by omega) (by omega) (by omega) (by omega) hOL hOT hGC hvC ll lr hinputsC shiftedCap (by omega)
    simp only [List.append_nil] at hrun
    let pre := shiftWordPrefix++multiplierDecisionInstructions++multiplierPrepareInstructions
    have hpre : pre.length=29 := by
      simp [pre,shiftWordPrefix_length,multiplierDecisionInstructions,multiplierPrepareInstructions]
    obtain ⟨rtime,hrGlobal,hrReloc⟩ := machineSteps_relocate pre rippleMachinePrefix
      (multiplierSwapInstructions++tail) 29 hpre o (194*B+2) localFrame r hrun prepared.elapsed
    have hentry : localFrame.relocate 29 prepared.elapsed=prepared := rfl
    rw [hentry] at hrGlobal
    let actual := r.relocate 29 rtime
    have rippleRun : machineSteps (multiplierMachinePrefix++tail) o (194*B+2) prepared=some actual := by
      simpa only [pre,multiplierMachinePrefix,List.append_assoc] using hrGlobal
    have apc : actual.pc=224 := by change 29+r.pc=224; rw [post.pc_eq]
    have rm (i : ℕ) (hi : i∉multiplierScratch) (hrec : i<G+3 ∨ G+3+48*B ≤ i)
        (hout : i<O ∨ O+B ≤ i) : actual.memory i=t.memory i := by
      change r.memory i=t.memory i
      rw [post.memory_eq i (not_mem_multiplierScratch_ripple i hi) hrec hout]
      exact lm i hi
    have rmeta (i : ℕ) (hi : i∈[19,20,23,30,31]) : actual.memory i=s.memory i := by
      have hlo : i<32 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
      have hnot : i∉rippleLoopScratch := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        simp only [rippleLoopScratch,rippleScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
        omega
      change r.memory i=s.memory i
      rw [post.memory_eq i hnot (Or.inl (by omega)) (Or.inl (by omega))]
      have hp4 : i≠4 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
      have hp5 : i≠5 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
      have hp6 : i≠6 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
      have hp7 : i≠7 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
      simp only [localFrame,prepared,multiplierPrepareResult,decision,multiplierDecisionResult,
        MachineState.write,hp4,hp5,hp6,hp7,↓reduceIte]
      apply tmeta i
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
      rcases hi with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    let result := multiplierSwapResult actual
    have swapRun : machineSteps (multiplierMachinePrefix++tail) o 3 actual=some result := by
      have hlen : (pre++relocateProgram 29 rippleMachinePrefix).length=224 := by
        simp [hpre,rippleMachinePrefix_length]
      simpa only [pre,multiplierMachinePrefix,List.append_assoc] using machineSteps_multiplier_swap
        (pre++relocateProgram 29 rippleMachinePrefix) tail hlen o actual apc post.halted_eq
    have fm (i : ℕ) (hi : i∉multiplierScratch) (hrec : i<G ∨ G+3+48*B ≤ i)
        (htab : i<T ∨ T+B ≤ i) (hout : i<O ∨ O+B ≤ i) : result.memory i=s.memory i := by
      rw [multiplierSwapResult_memory actual i hi,rm i hi (by omega) hout]
      exact tm i hi (by omega) htab
    refine ⟨result,?_,?_,?_⟩
    · simp only [↓reduceIte]
      rw [show shiftWordSteps B+1+(194*B+9)=shiftWordSteps B+(1+(4+((194*B+2)+3))) by omega,
        machineSteps_add,shiftRun,Option.bind_some,machineSteps_add,decisionRun,Option.bind_some,
        machineSteps_add,prepareRun,Option.bind_some,machineSteps_add,rippleRun,Option.bind_some]
      exact swapRun
    · refine ⟨rfl,post.halted_eq,?_,?_,?_,?_,?_,?_,?_,?_,?_,
        post.input_eq.trans hti,post.answer_eq.trans hta,post.output_eq.trans hto,
        post.query_eq.trans htq,post.history_eq.trans hthist,fm⟩
      · simpa [result,multiplierSwapResult,MachineState.write,actual,MachineState.relocate] using post.wire_eq
      · simpa [result,multiplierSwapResult,MachineState.write,actual,MachineState.relocate] using post.pointer_eq
      · simp [result,multiplierSwapResult,MachineState.write,rmeta,hOmem]
      · simp [result,multiplierSwapResult,MachineState.write,rmeta,hTmem]
      · intro i hi
        rw [multiplierSwapResult_memory actual _ (not_mem_multiplierScratch _ (by omega))]
        simp only [multiplierRecordWords,↓reduceIte] at hi ⊢
        by_cases hi3 : i<3
        · rw [List.getElem_append_left hi3,
            rm _ (not_mem_multiplierScratch _ (by omega)) (Or.inl (by omega)) (Or.inr (by omega))]
          have hz := htgate ⟨i,hi3⟩
          rw [hz]
          interval_cases i <;> rfl
        · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt hi3)]
          have hiR : i-3<(rippleWordRecords B (v+1) inputs (shiftedWireIndex v previous) v).length := by
            simp only [List.length_append,List.length_cons,List.length_nil,rippleWordRecords_length] at hi
            rw [rippleWordRecords_length]; omega
          have hr := post.records_eq (i-3) hiR
          simpa only [List.length_cons,List.length_nil,actual,MachineState.relocate,
            show (0+1+1+1:ℕ)=3 from rfl,show G+3+(i-3)=G+i by omega] using hr
      · intro i
        change result.memory (O+i.val)=v+1+16*(B-1-i.val)+13
        rw [multiplierSwapResult_memory actual _ (not_mem_multiplierScratch _ (by omega))]
        exact post.sums_eq i
      · intro i
        rw [fm _ (not_mem_multiplierScratch _ (by omega)) (Or.inl (by omega)) (by omega) (by omega)]
        exact hinputs i
      · intro i
        have hi := i.isLt
        apply fm _ _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        simp only [multiplierScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
        omega
      · intro i hi
        obtain ⟨hnot,hlo⟩ := multiplier_metadata_indices i hi
        exact fm i hnot (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    · have hBW := Nat.le_mul_of_pos_right B hK
      have hBC := wordLength_mono (show B ≤ cap by omega)
      have hLC := wordLength_mono (show L ≤ cap by omega)
      have hTC := wordLength_mono (show T ≤ cap by omega)
      have hOC := wordLength_mono (show O ≤ cap by omega)
      have hprep : multiplierPrepareCost decision ≤ 102*wordLength cap := by
        simp only [multiplierPrepareCost,decision,multiplierDecisionResult,
          tmeta 19 (by simp),tmeta 20 (by simp),tmeta 23 (by simp),tmeta 31 (by simp),
          hLmem,hBmem,hTmem,hOmem]
        omega
      have hswap : multiplierSwapCost actual ≤ 87*wordLength cap := by
        simp only [multiplierSwapCost,rmeta 23 (by simp),rmeta 31 (by simp),hTmem,hOmem]
        omega
      change r.elapsed ≤ 0+20000*B*wordLength cap+27 at rcost
      change rtime+0 ≤ t.elapsed+26+multiplierPrepareCost decision+r.elapsed+(194*B+2)*(3*wordLength 29) at hrReloc
      rw [show wordLength 29=5 from rfl] at hrReloc
      change rtime+multiplierSwapCost actual ≤ _
      nlinarith only [htcost,rcost,hrReloc,hprep,hswap,hK,hBW]

/-- The actual generated suffix and current output table belong to the same existing typed source circuit. -/
theorem machineSteps_multiplierStep_splice (tail : Program) (o : Oracle) {m n B : ℕ}
    (base : GateChain m n) (c : BooleanCircuit B B) (wiring : Fin B → Fin n)
    (s : MachineState) (bit : Bool) (L T O G cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false)
    (hLmem : s.memory 19=L) (hBmem : s.memory 20=B) (hTmem : s.memory 23=T)
    (hOmem : s.memory 31=O) (hbit : s.memory 24=bit.toNat)
    (hvmem : s.memory 8=n+c.gateCount) (hGmem : s.memory 12=G)
    (hL : 32 ≤ L) (hT : 32 ≤ T) (hO : 32 ≤ O)
    (hLG : L+B ≤ G) (hTG : T+B ≤ G) (hOG : O+B ≤ G)
    (hLT : L+B ≤ T ∨ T+B ≤ L) (hOL : O+B ≤ L ∨ L+B ≤ O)
    (hOT : O+B ≤ T ∨ T+B ≤ O)
    (hGC : G+3+(if bit then 48*B else 0) ≤ cap)
    (hvC : n+c.gateCount+1+(if bit then 16*B else 0) ≤ cap)
    (hinputs : ∀ i : Fin B, s.memory (L+i.val)=(wiring i).val)
    (hprevious : ∀ i : Fin B, s.memory (T+i.val)=((base.splice c.chain wiring).2 (c.outputs i)).val) :
    ∃ result,
      machineSteps (multiplierMachinePrefix++tail) o
        (shiftWordSteps B+1+(if bit then 194*B+9 else 0)) s=some result ∧
      MultiplierStepPost s result bit B L T O G (n+c.gateCount)
        (fun i => (wiring i).val) (fun i => ((base.splice c.chain wiring).2 (c.outputs i)).val) ∧
      result.elapsed ≤ s.elapsed+40000*(B+1)*wordLength cap ∧
      (∀ i, i < 3+(if bit then 48*B else 0) →
        ((base.splice (BooleanCircuit.multiplierStep bit c).chain wiring).1.ramWords)[(base.splice c.chain wiring).1.ramWords.length+i]? = some (result.memory (G+i))) ∧
      (∀ i : Fin B, result.memory ((if bit then O else T)+i.val)=
        ((base.splice (BooleanCircuit.multiplierStep bit c).chain wiring).2
          ((BooleanCircuit.multiplierStep bit c).outputs i)).val) := by
  have hinputC (i : Fin B) : (wiring i).val ≤ cap := by have hi := (wiring i).isLt; omega
  have hprevC (i : Fin B) : ((base.splice c.chain wiring).2 (c.outputs i)).val ≤ cap := by
    have hi := ((base.splice c.chain wiring).2 (c.outputs i)).isLt
    change ((base.splice c.chain wiring).2 (c.outputs i)).val<n+c.gateCount at hi
    omega
  obtain ⟨result,hr,post,hcost⟩ := machineSteps_multiplierStep tail o s bit B L T O G
    (n+c.gateCount) cap (fun i => (wiring i).val)
    (fun i => ((base.splice c.chain wiring).2 (c.outputs i)).val)
    hp hh hLmem hBmem hTmem hOmem hbit hvmem hGmem hL hT hO hLG hTG hOG
    hLT hOL hOT hGC hvC hinputs hprevious hinputC hprevC
  refine ⟨result,hr,post,hcost,?_,?_⟩
  · intro i hi
    rw [GateChain.splice_multiplierStep_ramWords,List.append_assoc]
    change ((base.splice c.chain wiring).1.ramWords++multiplierRecordWords bit B (n+c.gateCount)
      (fun j => (wiring j).val) (fun j => ((base.splice c.chain wiring).2 (c.outputs j)).val))[(base.splice c.chain wiring).1.ramWords.length+i]? = _
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    have hlen : i<(multiplierRecordWords bit B (n+c.gateCount) (fun j => (wiring j).val)
        (fun j => ((base.splice c.chain wiring).2 (c.outputs j)).val)).length := by
      simpa only [multiplierRecordWords_length] using hi
    rw [List.getElem?_eq_getElem hlen,post.records_eq i hlen]
  · intro i
    rw [post.outputs_eq,GateChain.splice_multiplierStep_output]

end Autoformalization.ReLUQuadrature
