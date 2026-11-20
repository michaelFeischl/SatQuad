module

public import Autoformalization.ReLUQuadrature.MachineReluBatchMemory
import Mathlib.Tactic.ClearExcept

/-! Actual one-word ReLU emission inside the enclosing forward batch loop. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem machineSteps_reluBatch_iteration (tail : Program) (o : Oracle) (s : MachineState)
    (B remaining L O T G N cap : ℕ) (inputs : Fin B → ℕ)
    (hBpos : 0 < B) (hp : s.pc=2) (hh : s.halted=false)
    (h13 : s.memory 13=remaining+1) (h15 : s.memory 15=L) (h23 : s.memory 23=O)
    (h20 : s.memory 20=B) (h22 : s.memory 22=1) (h30 : s.memory 30=T)
    (h8 : s.memory 8=N) (h12 : s.memory 12=G)
    (hL : 32≤L) (hO : 32≤O) (hT : 32≤T) (hG : 32≤G)
    (hLG : L+B≤G) (hOG : O+B≤G) (hTG : T+B≤G)
    (hOL : O+B≤L ∨ L+B≤O) (hOT : O+B≤T ∨ T+B≤O) (hTL : T+B≤L ∨ L+B≤T)
    (hGC : G+3*(B+1)≤cap) (hNC : N+B+1≤cap) (hcount : remaining+1≤cap)
    (hinputs : ∀ i : Fin B, s.memory (L+i.val)=inputs i) (hvalues : ∀ i, inputs i≤cap) :
    ∃ result, machineSteps (reluBatchPrefix++tail) o (21*B+38) s=some result ∧
      ReluBatchIterationPost s result B remaining L O T G N inputs ∧
      result.elapsed≤s.elapsed+5000*(B+1)*wordLength cap := by
  let setup := reluBatchPrepareResult s
  let localFrame := {setup with pc:=0,elapsed:=0}
  have lm (a : ℕ) (h4 : a≠4) (h5 : a≠5) (h6 : a≠6) (h7 : a≠7) :
      localFrame.memory a=s.memory a := reluBatchPrepare_memory s a h4 h5 h6 h7
  obtain ⟨r,hr,post,rcost⟩ := machineSteps_reluMask_loop [] o B L O T G N cap inputs localFrame
    rfl hh h15 h23 h20 h30 ((lm 8 (by decide) (by decide) (by decide) (by decide)).trans h8)
    ((lm 12 (by decide) (by decide) (by decide) (by decide)).trans h12)
    hL hO hT hG hLG hOG hTG hOL hOT hTL (by omega) (by omega)
    (fun i => (lm _ (by omega) (by omega) (by omega) (by omega)).trans (hinputs i)) hvalues
  simp only [List.append_nil,show B≠0 by omega,ite_false] at hr
  obtain ⟨elapsed,hrel,hrelcost⟩ := machineSteps_relocate reluBatchBeforeWord reluMaskPrefix
    (reluBatchFooter++reluBatchEmpty++tail) 7 reluBatchBeforeWord_length o (21*B+29) localFrame r hr setup.elapsed
  have hentry : localFrame.relocate 7 setup.elapsed=setup := rfl
  rw [hentry] at hrel
  let ready := r.relocate 7 elapsed
  have readyPc : ready.pc=55 := by change 7+r.pc=55; rw [post.pc_eq]
  have readyKeep (a : ℕ) (ha : a<32) (hn : a∉reluMaskScratch) : ready.memory a=s.memory a := by
    change r.memory a=_
    rw [post.memory_eq a hn (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    apply lm
    all_goals
      clear * - hn
      simp only [reluMaskScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
      tauto
  have r13 := (readyKeep 13 (by decide) (by decide)).trans h13
  have r15 := (readyKeep 15 (by decide) (by decide)).trans h15
  have r23 := (readyKeep 23 (by decide) (by decide)).trans h23
  have r20 := (readyKeep 20 (by decide) (by decide)).trans h20
  have r22 := (readyKeep 22 (by decide) (by decide)).trans h22
  have r30 := (readyKeep 30 (by decide) (by decide)).trans h30
  let result := reluBatchFooterResult ready
  have fin := machineSteps_reluBatch_footer (reluBatchBeforeWord++relocateProgram 7 reluMaskPrefix)
    (reluBatchEmpty++tail) (by simp [reluBatchBeforeWord_length,relocateProgram,reluMaskPrefix_length])
    o ready readyPc post.halted_eq r22
  have fm (a : ℕ) (h13 : a≠13) (h15 : a≠15) (h23 : a≠23) : result.memory a=r.memory a :=
    reluBatchFooter_memory ready a h13 h15 h23
  refine ⟨result,?_,?_,?_⟩
  · have hpRun := machineSteps_reluBatch_prepare tail o s hp hh (by omega)
    have hrRun : machineSteps (reluBatchPrefix++tail) o (21*B+29) setup=some ready := by
      simpa only [reluBatchPrefix,List.append_assoc] using hrel
    have hfRun : machineSteps (reluBatchPrefix++tail) o 4 ready=some result := by
      simpa only [reluBatchPrefix,List.append_assoc] using fin
    rw [show 21*B+38=5+((21*B+29)+4) by omega,machineSteps_add,hpRun,Option.bind_some,
      machineSteps_add,hrRun,Option.bind_some]
    exact hfRun
  · refine ⟨rfl,post.halted_eq,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,post.input_eq,post.answer_eq,
      post.output_eq,post.query_eq,post.history_eq,?_⟩
    · simp [result,reluBatchFooterResult,MachineState.write,r13]
    · simp [result,reluBatchFooterResult,MachineState.write,r15,r20]
    · simp [result,reluBatchFooterResult,MachineState.write,r23,r20]
    · exact (fm 20 (by decide) (by decide) (by decide)).trans r20
    · exact (fm 22 (by decide) (by decide) (by decide)).trans r22
    · exact (fm 30 (by decide) (by decide) (by decide)).trans r30
    · rw [fm 8 (by decide) (by decide) (by decide),post.wire_eq,ite_eq_right (by omega)]
      omega
    · rw [fm 12 (by decide) (by decide) (by decide),post.pointer_eq,ite_eq_right (by omega)]
    · intro i hi
      rw [fm _ (by omega) (by omega) (by omega)]
      exact post.records_eq i hi
    · intro i
      rw [fm _ (by omega) (by omega) (by omega)]
      exact post.outputs_eq i
    · intro a ha hrec hout hmask
      have hs : a∉reluMaskScratch ∧ a≠13 ∧ a≠15 ∧ a≠23 := by
        clear * - ha
        simp only [reluBatchScratch,List.mem_cons,not_or] at ha
        tauto
      rw [fm a hs.2.1 hs.2.2.1 hs.2.2.2,post.memory_eq a hs.1
        (by simpa only [show B≠0 by omega,ite_false] using hrec) hout hmask]
      apply lm
      all_goals
        clear * - hs
        simp only [reluMaskScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
        tauto
  · have W := wordLength_pos cap
    have WB := wordLength_mono (show B≤cap by omega)
    have WL := wordLength_mono (show L≤cap by omega)
    have WO := wordLength_mono (show O≤cap by omega)
    have WT := wordLength_mono (show T≤cap by omega)
    have WC := wordLength_mono hcount
    have prepCost : setup.elapsed≤s.elapsed+83*wordLength cap := by
      change s.elapsed+reluBatchPrepareCost s≤_
      simp only [reluBatchPrepareCost,h13,h15,h23,h20,h30]
      clear * - W WB WL WO WT WC
      omega
    have footerCost : reluBatchFooterCost ready≤105*wordLength cap := by
      simp only [reluBatchFooterCost,r15,r23,r20,r13]
      clear * - W WB WL WO WC
      omega
    change r.elapsed≤0+2000*(B+1)*wordLength cap at rcost
    change elapsed+0≤setup.elapsed+r.elapsed+(21*B+29)*(3*wordLength 7) at hrelcost
    rw [show wordLength 7=3 from rfl] at hrelcost
    change elapsed+reluBatchFooterCost ready≤_
    have hscale := Nat.mul_le_mul_left (B+1) W
    nlinarith only [prepCost,footerCost,rcost,hrelcost,hscale,W]

end Autoformalization.ReLUQuadrature
