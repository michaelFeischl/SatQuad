module

public import Autoformalization.ReLUQuadrature.MachineConstantMultiplierMemory

/-! Actual MSB-first iteration of the fixed source constant-multiplier generator. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- A real coefficient load, complete shifted-add step and real pointer/count update. -/
theorem machineSteps_constantMultiplier_iteration (tail : Program) (o : Oracle) (s : MachineState)
    (bit : Bool) (B L T O G v cap : ℕ) (inputs previous : Fin B → ℕ)
    (hp : s.pc=20) (hh : s.halted=false) (hc : s.memory 13≠0)
    (hcC : s.memory 13 ≤ cap) (hptrC : s.memory 15 ≤ cap)
    (hLmem : s.memory 19=L) (hBmem : s.memory 20=B) (hTmem : s.memory 23=T)
    (hOmem : s.memory 31=O) (hbit : s.memory (s.memory 15)=bit.toNat)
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
    ∃ result, machineSteps (constantMultiplierMachinePrefix++tail) o
        (shiftWordSteps B+7+(if bit then 194*B+9 else 0)) s=some result ∧
      ConstantMultiplierIterationPost s result bit B L T O G v inputs previous ∧
      result.elapsed ≤ s.elapsed+45000*(B+1)*wordLength cap := by
  let prepared := constantMultiplierLoadResult s
  let localFrame := {prepared with pc:=0,elapsed:=0}
  have lm (i : ℕ) (hi : i≠24) : localFrame.memory i=s.memory i := by
    simp [localFrame,prepared,constantMultiplierLoadResult,MachineState.write,hi]
  let pre0 := constantMultiplierInitInstructions++relocateProgram 7 appendGatePrefix++relocateProgram 14 fillPrefix
  have hpre0 : pre0.length=20 := by decide
  have loadRun : machineSteps (constantMultiplierMachinePrefix++tail) o 2 s=some prepared := by
    simpa only [pre0,constantMultiplierMachinePrefix,List.append_assoc] using
      machineSteps_constantMultiplier_load pre0 (relocateProgram 22 multiplierMachinePrefix++
        constantMultiplierFooterInstructions++tail) hpre0 o s hp hh hc
  obtain ⟨r,hrun,post,rcost⟩ := machineSteps_multiplierStep [] o localFrame bit B L T O G v cap inputs previous
    rfl hh (by rw [lm 19 (by decide)]; exact hLmem) (by rw [lm 20 (by decide)]; exact hBmem)
    (by rw [lm 23 (by decide)]; exact hTmem) (by rw [lm 31 (by decide)]; exact hOmem)
    hbit (by rw [lm 8 (by decide)]; exact hvmem) (by rw [lm 12 (by decide)]; exact hGmem)
    hL hT hO hLG hTG hOG hLT hOL hOT hGC hvC
    (fun i => (lm _ (by omega)).trans (hinputs i)) (fun i => (lm _ (by omega)).trans (hprevious i))
    hinputsC hpreviousC
  simp only [List.append_nil] at hrun
  let pre := pre0++constantMultiplierLoadInstructions
  have hpre : pre.length=22 := by simp [pre,hpre0,constantMultiplierLoadInstructions]
  obtain ⟨rtime,hrGlobal,hrReloc⟩ := machineSteps_relocate pre multiplierMachinePrefix
    (constantMultiplierFooterInstructions++tail) 22 hpre o
    (shiftWordSteps B+1+(if bit then 194*B+9 else 0)) localFrame r hrun prepared.elapsed
  have hentry : localFrame.relocate 22 prepared.elapsed=prepared := rfl
  rw [hentry] at hrGlobal
  let actual := r.relocate 22 rtime
  have stepRun : machineSteps (constantMultiplierMachinePrefix++tail) o
      (shiftWordSteps B+1+(if bit then 194*B+9 else 0)) prepared=some actual := by
    simpa only [pre,pre0,constantMultiplierMachinePrefix,List.append_assoc] using hrGlobal
  have rm (i : ℕ) (hi : i∉multiplierScratch) (hrec : i<G ∨ G+3+(if bit then 48*B else 0) ≤ i)
      (htab : i<T ∨ T+B ≤ i) (hout : i<O ∨ O+B ≤ i) : actual.memory i=s.memory i := by
    change r.memory i=s.memory i
    rw [post.memory_eq i hi hrec htab hout]
    exact lm i (by intro h; subst i; exact hi (by decide))
  have r13 : actual.memory 13=s.memory 13 :=
    rm 13 (by decide) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have r15 : actual.memory 15=s.memory 15 :=
    rm 15 (by decide) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have apc : actual.pc=249 := by change 22+r.pc=249; rw [post.pc_eq]
  let result := constantMultiplierFooterResult actual
  have footerRun : machineSteps (constantMultiplierMachinePrefix++tail) o 4 actual=some result := by
    have hlen : (pre++relocateProgram 22 multiplierMachinePrefix).length=249 := by
      simp [hpre,multiplierMachinePrefix_length]
    simpa only [pre,pre0,constantMultiplierMachinePrefix,List.append_assoc] using
      machineSteps_constantMultiplier_footer (pre++relocateProgram 22 multiplierMachinePrefix) tail hlen o
        actual apc post.halted_eq
  have fm (i : ℕ) (hi : i∉constantMultiplierScratch) (hrec : i<G ∨ G+3+(if bit then 48*B else 0) ≤ i)
      (htab : i<T ∨ T+B ≤ i) (hout : i<O ∨ O+B ≤ i) : result.memory i=s.memory i := by
    rw [constantMultiplierFooterResult_memory actual i hi]
    exact rm i (constantMultiplierScratch_not_mem_step i hi) hrec htab hout
  refine ⟨result,?_,?_,?_⟩
  · rw [show shiftWordSteps B+7+(if bit then 194*B+9 else 0)=
      2+((shiftWordSteps B+1+(if bit then 194*B+9 else 0))+4) by omega,
      machineSteps_add,loadRun,Option.bind_some,machineSteps_add,stepRun,Option.bind_some]
    exact footerRun
  · refine ⟨rfl,?_,?_,post.halted_eq,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      post.input_eq,post.answer_eq,post.output_eq,post.query_eq,post.history_eq,fm⟩
    · simp [result,constantMultiplierFooterResult,MachineState.write,r13]
    · simp [result,constantMultiplierFooterResult,MachineState.write,r15]
    · simpa [result,constantMultiplierFooterResult,MachineState.write,actual,MachineState.relocate] using post.wire_eq
    · simpa [result,constantMultiplierFooterResult,MachineState.write,actual,MachineState.relocate] using post.pointer_eq
    · simpa [result,constantMultiplierFooterResult,MachineState.write,actual,MachineState.relocate] using post.current_pointer_eq
    · simpa [result,constantMultiplierFooterResult,MachineState.write,actual,MachineState.relocate] using post.spare_pointer_eq
    · intro i hi
      rw [constantMultiplierFooterResult_memory actual _ (not_mem_constantMultiplierScratch _ (by omega))]
      exact post.records_eq i hi
    · intro i
      have hb : 32 ≤ (if bit then O else T)+i.val := by split <;> omega
      rw [constantMultiplierFooterResult_memory actual _ (not_mem_constantMultiplierScratch _ hb)]
      exact post.outputs_eq i
    · intro i
      rw [constantMultiplierFooterResult_memory actual _ (not_mem_constantMultiplierScratch _ (by omega))]
      exact post.input_table_eq i
    · intro i
      have hi := i.isLt
      apply fm _ _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      simp only [constantMultiplierScratch,multiplierScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
      omega
    · intro i hi
      have hlo : i<32 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; omega
      apply fm i _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      simp only [constantMultiplierScratch,multiplierScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
  · have hK := wordLength_pos cap
    have hBW := Nat.le_mul_of_pos_right B hK
    have hcountW := wordLength_mono hcC
    have hptrW := wordLength_mono hptrC
    have hbitW := wordLength_mono (show bit.toNat ≤ cap by have h := Bool.toNat_le bit; omega)
    have hload : constantMultiplierLoadCost s ≤ 47*wordLength cap := by
      simp only [constantMultiplierLoadCost,hbit]
      omega
    have hfooter : constantMultiplierFooterCost actual ≤ 113*wordLength cap := by
      simp only [constantMultiplierFooterCost,r13,r15]
      omega
    have hs := shiftWordSteps_le B
    have hd : (if bit then 194*B+9 else 0) ≤ 194*B+9 := by split <;> omega
    change r.elapsed ≤ 0+40000*(B+1)*wordLength cap at rcost
    change rtime+0 ≤ s.elapsed+constantMultiplierLoadCost s+r.elapsed+
      (shiftWordSteps B+1+(if bit then 194*B+9 else 0))*(3*wordLength 22) at hrReloc
    rw [show wordLength 22=5 from rfl] at hrReloc
    change rtime+constantMultiplierFooterCost actual ≤ _
    nlinarith only [hK,hBW,hload,hfooter,hs,hd,rcost,hrReloc]

end Autoformalization.ReLUQuadrature
