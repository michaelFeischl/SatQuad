module

public import Autoformalization.ReLUQuadrature.MachineReluMaskMemory

/-! Actual ReLU sign-gate, mask-table fill and whole-word AND compilation. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Execute the sign gate and real mask fill before entering the AND block. -/
theorem machineSteps_reluMask_prepare (tail : Program) (oracle : Oracle) (s : MachineState)
    (cap : ℕ) (hp : s.pc=0) (hh : s.halted=false) (hB : 0<s.memory 6)
    (hL : 32≤s.memory 4) (hT : 32≤s.memory 7) (hG : 32≤s.memory 12)
    (hLC : s.memory 4≤cap) (hOC : s.memory 5≤cap)
    (hTC : s.memory 7+s.memory 6≤cap) (hGC : s.memory 12+3≤cap)
    (hnC : s.memory 8≤cap) (hsC : s.memory (s.memory 4)≤cap) :
    ∃ ea ef,
      machineSteps (reluMaskPrefix++tail) oracle (5*s.memory 6+26) s =
        some (reluMaskReadyState s ea ef) ∧
      (reluMaskReadyState s ea ef).elapsed ≤ s.elapsed+1000*(s.memory 6+1)*wordLength cap := by
  let setup := reluMaskSetupResult s
  have hc := reluMaskSetup_controls s hL
  have hs := machineSteps_reluMask_setup tail oracle s hp hh (by omega) hL
  let localAppend := {setup with pc:=0}
  have happ := machineSteps_appendGate_from_state [] oracle localAppend rfl hh hc.2.2.2.2.1
    (by change 32≤setup.memory 12; rw [hc.2.2.2.1]; exact hG)
  simp only [List.append_nil] at happ
  simp only [localAppend] at happ
  rw [hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2.2.1,hc.2.2.2.2.2.2.1,hc.2.2.2.2.2.2.2.1] at happ
  obtain ⟨ea,ha,haCost⟩ := machineSteps_relocate reluMaskSetup appendGatePrefix
    (reluMaskFillSetup++relocateProgram 20 fillPrefix++reluMaskAndSetup++relocateProgram 30 andMachinePrefix++tail)
    10 rfl oracle 7 localAppend _ happ setup.elapsed
  have hentry : localAppend.relocate 10 setup.elapsed=setup := rfl
  rw [hentry] at ha
  change machineSteps _ oracle 7 setup=some (reluMaskAppendState s ea) at ha
  have haRun : machineSteps (reluMaskPrefix++tail) oracle 7 setup=some (reluMaskAppendState s ea) := by
    simpa only [reluMaskPrefix,reluMaskBeforeAnd,reluMaskBeforeFill,List.append_assoc] using ha
  let app := reluMaskAppendState s ea
  have ac := reluMaskAppend_controls s ea hG
  change app.memory 8=s.memory 8+1 ∧ app.memory 12=s.memory 12+3 ∧
    app.memory 16=s.memory 4 ∧ app.memory 17=s.memory 5 ∧ app.memory 18=s.memory 6 ∧
    app.memory 19=s.memory 7 ∧ app.memory 21=s.memory 8 at ac
  have hprep := machineSteps_reluMask_fillSetup tail oracle app rfl rfl
  let fillStart := reluMaskFillSetupResult app
  have f4 : fillStart.memory 4=s.memory 6 := by simp [fillStart,reluMaskFillSetupResult,MachineState.write,ac.2.2.2.2.1]
  have f5 : fillStart.memory 5=s.memory 7 := by simp [fillStart,reluMaskFillSetupResult,MachineState.write,ac.2.2.2.2.2.1]
  have f6 : fillStart.memory 6=s.memory 8 := by simp [fillStart,reluMaskFillSetupResult,MachineState.write,ac.2.2.2.2.2.2]
  let localFill := {fillStart with pc:=0}
  have hfentry : fillEntry localFill (s.memory 6) (s.memory 7) (s.memory 8)=localFill := by
    rw [← f4,← f5,← f6]
    exact fillEntry_eq_self localFill rfl rfl
  obtain ⟨el,hfill,hfillCost⟩ := machineSteps_fill [] oracle localFill (s.memory 6) (s.memory 7)
    (s.memory 8) cap hT hTC hnC
  rw [hfentry] at hfill
  simp only [List.append_nil] at hfill
  obtain ⟨ef,hfr,hfrCost⟩ := machineSteps_relocate reluMaskBeforeFill fillPrefix
    (reluMaskAndSetup++relocateProgram 30 andMachinePrefix++tail) 20 reluMaskBeforeFill_length
    oracle (5*s.memory 6+2) localFill _ hfill fillStart.elapsed
  have hfentry' : localFill.relocate 20 fillStart.elapsed=fillStart := rfl
  rw [hfentry'] at hfr
  change machineSteps _ oracle (5*s.memory 6+2) fillStart=some (reluMaskFilledState s ea ef) at hfr
  have hfRun : machineSteps (reluMaskPrefix++tail) oracle (5*s.memory 6+2) fillStart=
      some (reluMaskFilledState s ea ef) := by
    simpa only [reluMaskPrefix,reluMaskBeforeAnd,List.append_assoc] using hfr
  have handprep := machineSteps_reluMask_andSetup tail oracle (reluMaskFilledState s ea ef) rfl rfl
  refine ⟨ea,ef,?_,?_⟩
  · rw [show 5*s.memory 6+26=10+(7+(3+((5*s.memory 6+2)+4))) by omega,
      machineSteps_add,hs,Option.bind_some,machineSteps_add,haRun,Option.bind_some,
      machineSteps_add,hprep,Option.bind_some,machineSteps_add,hfRun,Option.bind_some]
    exact handprep
  · have hW := wordLength_pos cap
    have hbc := wordLength_mono (show s.memory 6≤cap by omega)
    have hlc := wordLength_mono hLC
    have hoc := wordLength_mono hOC
    have htc := wordLength_mono (show s.memory 7≤cap by omega)
    have hnc := wordLength_mono hnC
    have hsc := wordLength_mono hsC
    have hsetup : setup.elapsed≤s.elapsed+154*wordLength cap := by
      rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.2]
      unfold reluMaskSetupCost
      omega
    have happcost := appendGateCost_le (s.memory 8) (s.memory 12) ⟨1,s.memory (s.memory 4),0⟩ cap
      hnC (by omega) (by change 1≤cap; omega) hsC (by change 0≤cap; omega)
    change ea+setup.elapsed≤setup.elapsed+(setup.elapsed+appendGateCost _ _ _)+7*(3*wordLength 10) at haCost
    have heacost : ea≤setup.elapsed+129*wordLength cap+84 := by
      rw [show wordLength 10=4 from rfl] at haCost
      omega
    have hpCost : fillStart.elapsed≤ea+63*wordLength cap := by
      change ea+reluMaskFillSetupCost app≤_
      simp only [reluMaskFillSetupCost,ac.2.2.2.2.1,ac.2.2.2.2.2.1,ac.2.2.2.2.2.2]
      omega
    change ef+fillStart.elapsed≤fillStart.elapsed+el+(5*s.memory 6+2)*(3*wordLength 20) at hfrCost
    change el≤fillStart.elapsed+100*(s.memory 6+1)*wordLength cap at hfillCost
    rw [show wordLength 20=5 from rfl] at hfrCost
    have hrCost : (reluMaskReadyState s ea ef).elapsed≤ef+84*wordLength cap := by
      change ef+reluMaskAndSetupCost (reluMaskFilledState s ea ef)≤_
      have hmem (i : ℕ) (hi : i<32) (hn : i ∉ [4,5,6,7]) :
          (reluMaskFilledState s ea ef).memory i=app.memory i := by
        rw [reluMaskFilled_memory _ _ _ _ hn,storeWordsMemory_outside _ _ _ _ (Or.inl (by omega))]
      simp only [reluMaskAndSetupCost,hmem 16 (by decide) (by decide),hmem 17 (by decide) (by decide),
        hmem 18 (by decide) (by decide),hmem 19 (by decide) (by decide),ac.2.2.1,ac.2.2.2.1,
        ac.2.2.2.2.1,ac.2.2.2.2.2.1]
      omega
    nlinarith only [hsetup,heacost,hpCost,hfillCost,hfrCost,hrCost,hW]

def reluMaskWordRecords (B n : ℕ) (inputs : Fin B → ℕ) : List ℕ :=
  if h : B=0 then [] else [1,inputs ⟨0,Nat.pos_of_ne_zero h⟩,0] ++ andWordRecords B (fun i => (inputs i,n))

structure ReluMaskPost (before after : MachineState) (B L O T G n : ℕ) (inputs : Fin B → ℕ) : Prop where
  pc_eq : after.pc=48
  halted_eq : after.halted=false
  wire_eq : after.memory 8=n+(if B=0 then 0 else B+1)
  pointer_eq : after.memory 12=G+(if B=0 then 0 else 3*(B+1))
  records_eq : ∀ i (hi : i < (reluMaskWordRecords B n inputs).length),
    after.memory (G+i)=(reluMaskWordRecords B n inputs)[i]
  outputs_eq : ∀ i : Fin B, after.memory (O+i.val)=n+1+i.val
  mask_eq : ∀ i : Fin B, after.memory (T+i.val)=n
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ a, a ∉ reluMaskScratch → (a<G ∨ G+(if B=0 then 0 else 3*(B+1))≤a) →
    (a<O ∨ O+B≤a) → (a<T ∨ T+B≤a) → after.memory a=before.memory a

/-- Complete executed ReLU compilation; table allocation and typed input references are caller data. -/
theorem machineSteps_reluMask_loop (tail : Program) (oracle : Oracle)
    (B L O T G n cap : ℕ) (inputs : Fin B → ℕ) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false)
    (h4 : s.memory 4=L) (h5 : s.memory 5=O) (h6 : s.memory 6=B)
    (h7 : s.memory 7=T) (h8 : s.memory 8=n) (h12 : s.memory 12=G)
    (hL : 32≤L) (hO : 32≤O) (hT : 32≤T) (hG : 32≤G)
    (hLG : L+B≤G) (hOG : O+B≤G) (hTG : T+B≤G)
    (hOL : O+B≤L ∨ L+B≤O) (hOT : O+B≤T ∨ T+B≤O) (hTL : T+B≤L ∨ L+B≤T)
    (hGC : G+3+3*B≤cap) (hnC : n+1+B≤cap)
    (hinputs : ∀ i : Fin B, s.memory (L+i.val)=inputs i) (hvalues : ∀ i, inputs i≤cap) :
    ∃ result, machineSteps (reluMaskPrefix++tail) oracle (if B=0 then 1 else 21*B+29) s=some result ∧
      ReluMaskPost s result B L O T G n inputs ∧
      result.elapsed≤s.elapsed+2000*(B+1)*wordLength cap := by
  by_cases hB : B=0
  · let result := {s with pc:=48,elapsed:=s.elapsed+14}
    refine ⟨result,?_,?_,?_⟩
    · simpa only [ite_eq_left hB] using machineSteps_reluMask_zero tail oracle s hp hh (h6.trans hB)
    · refine ⟨rfl,hh,?_,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
      · change s.memory 8=_; simpa only [ite_eq_left hB,Nat.add_zero] using h8
      · change s.memory 12=_; simpa only [ite_eq_left hB,Nat.add_zero] using h12
      · intro i hi; simp [reluMaskWordRecords,hB] at hi
      · intro i; have hi := i.isLt; omega
      · intro i; have hi := i.isLt; omega
      · intros; rfl
    · have hw := wordLength_pos cap
      change s.elapsed+14≤_
      simp only [hB,zero_add,Nat.mul_one]
      omega
  · have hpos : 0<B := Nat.pos_of_ne_zero hB
    have hsign : s.memory (s.memory 4)=inputs ⟨0,hpos⟩ := by simpa [h4] using hinputs ⟨0,hpos⟩
    obtain ⟨ea,ef,hprep,hprepCost⟩ := machineSteps_reluMask_prepare tail oracle s cap hp hh
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by rw [hsign]; exact hvalues _)
    rw [h6] at hprep hprepCost
    let ready := reluMaskReadyState s ea ef
    have rc := reluMaskReady_controls s ea ef (by omega) (by omega)
    simp only [h4,h5,h6,h7,h8,h12] at rc
    have hready (i : Fin B) : ready.memory (L+i.val)=inputs i ∧ ready.memory (T+i.val)=n := by
      constructor
      · rw [reluMaskReady_outside _ _ _ _ (not_mem_reluMaskScratch _ (by omega))
          (by rw [h7,h6]; omega) (by rw [h12]; left; omega)]
        exact hinputs i
      · have hmask := reluMaskReady_mask s ea ef (by omega) ⟨i.val,by omega⟩
        simpa only [h7,h8] using hmask
    let localAnd := {ready with pc:=0}
    obtain ⟨andResult,hand,ap,handCost⟩ := machineSteps_and_loop [] oracle B L T O (G+3) (n+1) cap
      (fun i => (inputs i,n)) localAnd rfl rc.2.1 rc.2.2.1 rc.2.2.2.2.2.1 rc.2.2.2.1
      rc.2.2.2.2.1 rc.2.2.2.2.2.2.1 rc.2.2.2.2.2.2.2
      hL hT hO (by omega) (by omega) (by omega) (by omega) hOL hOT (by omega) (by omega)
      hready (fun i => ⟨hvalues i,by omega⟩)
    simp only [List.append_nil] at hand
    obtain ⟨e,hr,hcost⟩ := machineSteps_relocate reluMaskBeforeAnd andMachinePrefix tail 30
      reluMaskBeforeAnd_length oracle (16*B+3) localAnd andResult hand ready.elapsed
    have he : localAnd.relocate 30 ready.elapsed=ready := rfl
    rw [he] at hr
    let result := andResult.relocate 30 e
    refine ⟨result,?_,?_,?_⟩
    · rw [ite_eq_right hB,show 21*B+29=(5*B+26)+(16*B+3) by omega,machineSteps_add,hprep,Option.bind_some]
      exact hr
    · have streams := reluMaskReady_streams s ea ef
      refine ⟨?_,ap.halted_eq,?_,?_,?_,ap.outputs_eq,?_,
        ap.input_eq.trans streams.1,ap.answer_eq.trans streams.2.1,
        ap.output_eq.trans streams.2.2.1,ap.query_eq.trans streams.2.2.2.1,
        ap.history_eq.trans streams.2.2.2.2,?_⟩
      · change 30+andResult.pc=48; rw [ap.pc_eq]
      · change andResult.memory 8=_; rw [ap.wire_eq,ite_eq_right hB]; omega
      · change andResult.memory 12=_; rw [ap.pointer_eq,ite_eq_right hB]; omega
      · intro i hi
        simp only [reluMaskWordRecords,dite_eq_right hB] at hi ⊢
        by_cases hi3 : i<3
        · rw [List.getElem_append_left (by simpa using hi3)]
          change andResult.memory (G+i)=_
          rw [ap.memory_eq _ (not_mem_andScratch _ (by omega)) (Or.inl (by omega)) (Or.inr (by omega))]
          have hs := reluMaskReady_signRecord s ea ef (by omega) (by omega) ⟨i,hi3⟩
          simpa only [h12,hsign] using hs
        · rw [List.getElem_append_right (by simp; omega)]
          have hib : i-3 < (andWordRecords B (fun i => (inputs i,n))).length := by
            simp only [List.length_append,List.length_cons,List.length_nil] at hi
            omega
          have hs := ap.records_eq (i-3) hib
          have heq : G+3+(i-3)=G+i := by omega
          change andResult.memory (G+i)=(andWordRecords B (fun i => (inputs i,n)))[i-3]
          simpa only [heq] using hs
      · intro i
        change andResult.memory (T+i.val)=n
        rw [ap.memory_eq _ (not_mem_andScratch _ (by omega)) (Or.inl (by omega)) (by omega)]
        exact (hready i).2
      · intro a ha hrec hout htemp
        have handScratch := not_mem_andScratch_of_not_mem_reluMaskScratch a ha
        change andResult.memory a=s.memory a
        rw [ap.memory_eq _ handScratch (by rw [ite_eq_right hB] at hrec; omega) hout]
        exact reluMaskReady_outside s ea ef a ha (by simpa only [h7,h6] using htemp)
          (by rw [ite_eq_right hB] at hrec; rw [h12]; omega)
    · change e≤_
      change e+ready.elapsed≤ready.elapsed+andResult.elapsed+(16*B+3)*(3*wordLength 30) at hcost
      change andResult.elapsed≤ready.elapsed+500*B*wordLength cap+36 at handCost
      rw [show wordLength 30=5 from rfl] at hcost
      have hw := wordLength_pos cap
      change ready.elapsed≤s.elapsed+1000*(B+1)*wordLength cap at hprepCost
      nlinarith only [hcost,handCost,hprepCost,hw]

/-- The generated record list is precisely the original typed ReLU circuit's physical splice. -/
theorem reluMaskWordRecords_splice {m n : ℕ} (base : GateChain m n) (B : ℕ) (wiring : Fin B → Fin n) :
    (base.splice (BooleanCircuit.reluMask B).chain wiring).1.ramWords=
      base.ramWords++reluMaskWordRecords B n (fun i => (wiring i).val) := by
  cases B with
  | zero => simp [GateChain.splice_reluMask_zero_ramWords,reluMaskWordRecords]
  | succ B =>
    rw [GateChain.splice_reluMask_succ_ramWords]
    simp [reluMaskWordRecords,andWordRecords,GateRecord.words]

theorem machineSteps_reluMask_loop_splice (tail : Program) (oracle : Oracle) {m n : ℕ}
    (base : GateChain m n) (B L O T G cap : ℕ) (wiring : Fin B → Fin n) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false)
    (h4 : s.memory 4=L) (h5 : s.memory 5=O) (h6 : s.memory 6=B)
    (h7 : s.memory 7=T) (h8 : s.memory 8=n) (h12 : s.memory 12=G)
    (hL : 32≤L) (hO : 32≤O) (hT : 32≤T) (hG : 32≤G)
    (hLG : L+B≤G) (hOG : O+B≤G) (hTG : T+B≤G)
    (hOL : O+B≤L ∨ L+B≤O) (hOT : O+B≤T ∨ T+B≤O) (hTL : T+B≤L ∨ L+B≤T)
    (hGC : G+3+3*B≤cap) (hnC : n+1+B≤cap)
    (hinputs : ∀ i : Fin B, s.memory (L+i.val)=(wiring i).val) :
    ∃ result, machineSteps (reluMaskPrefix++tail) oracle (if B=0 then 1 else 21*B+29) s=some result ∧
      ReluMaskPost s result B L O T G n (fun i => (wiring i).val) ∧
      result.elapsed≤s.elapsed+2000*(B+1)*wordLength cap ∧
      (∀ i, i < (reluMaskWordRecords B n (fun j => (wiring j).val)).length →
        (base.splice (BooleanCircuit.reluMask B).chain wiring).1.ramWords[base.ramWords.length+i]?=
          some (result.memory (G+i))) ∧
      (∀ i : Fin B, result.memory (O+i.val)=((base.splice (BooleanCircuit.reluMask B).chain wiring).2
        ((BooleanCircuit.reluMask B).outputs i)).val) := by
  have hv (i : Fin B) : (wiring i).val≤cap := by have hi := (wiring i).isLt; omega
  obtain ⟨result,hr,post,hcost⟩ := machineSteps_reluMask_loop tail oracle B L O T G n cap
    (fun i => (wiring i).val) s hp hh h4 h5 h6 h7 h8 h12 hL hO hT hG hLG hOG hTG hOL hOT hTL hGC hnC hinputs hv
  refine ⟨result,hr,post,hcost,?_,?_⟩
  · intro i hi
    rw [reluMaskWordRecords_splice,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hi,post.records_eq i hi]
  · intro i
    cases B with
    | zero => exact i.elim0
    | succ B => rw [post.outputs_eq,GateChain.splice_reluMask_succ_output]

end Autoformalization.ReLUQuadrature
