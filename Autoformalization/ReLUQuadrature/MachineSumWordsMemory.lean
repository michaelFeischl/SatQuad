module

public import Autoformalization.ReLUQuadrature.MachineSumWordsSteps

/-! Exact initial RAM and control frames for actual tail-first summation. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def sumWordsInitScratch : List ℕ := [4,5,6,7,8,9,10,11,12,14]
def sumWordsScratch : List ℕ := 13::15::16::23::31::rippleLoopScratch

theorem not_mem_sumWordsInitScratch (i : ℕ) (hi : 32 ≤ i) : i∉sumWordsInitScratch := by
  simp only [sumWordsInitScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
  omega

theorem not_mem_sumWordsScratch (i : ℕ) (hi : 32 ≤ i) : i∉sumWordsScratch := by
  simp only [sumWordsScratch,rippleLoopScratch,rippleScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
  omega

/-- Literal source zeroWord: one real false gate followed by B actual RAM stores. -/
theorem machineSteps_sumWords_zeroWord (tail : Program) (o : Oracle) (s : MachineState)
    (B T G n cap : ℕ) (hp : s.pc=0) (hh : s.halted=false)
    (hB : s.memory 20=B) (hT : s.memory 23=T) (hn : s.memory 8=n) (hG : s.memory 12=G)
    (hbase : 32 ≤ T) (hTG : T+B ≤ G) (hGC : G+3 ≤ cap) (hnC : n+1 ≤ cap) :
    ∃ result, machineSteps (sumWordsZeroPrefix++tail) o (5*B+16) s=some result ∧
      result.pc=20 ∧ result.halted=false ∧ result.memory 8=n+1 ∧ result.memory 12=G+3 ∧
      (∀ i : Fin B, result.memory (T+i.val)=n) ∧
      (∀ i : Fin 3, result.memory (G+i.val)=0) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      (∀ i, i∉sumWordsInitScratch → (i<T ∨ T+B ≤ i) → (i<G ∨ G+3 ≤ i) → result.memory i=s.memory i) ∧
      result.elapsed ≤ s.elapsed+2000*(B+1)*wordLength cap := by
  let init := sumWordsZeroInitResult s
  let af := {init with pc:=0,elapsed:=0}
  let ar := appendGateResult af n G ⟨0,0,0⟩
  have hinit := machineSteps_sumWords_zero_init tail o s hp hh
  have harun := machineSteps_appendGate_from_state [] o af rfl hh rfl
    (show 32 ≤ af.memory 12 from by change 32 ≤ s.memory 12; omega)
  change machineSteps appendGatePrefix o 7 af=some (appendGateResult af (s.memory 8) (s.memory 12) ⟨0,0,0⟩) at harun
  rw [hn,hG] at harun
  let afterFill := tail
  obtain ⟨atime,haGlobal,haReloc⟩ := machineSteps_relocate sumWordsZeroInitInstructions appendGatePrefix
    (relocateProgram 14 fillPrefix++afterFill) 7 rfl o 7 af ar harun init.elapsed
  have haentry : af.relocate 7 init.elapsed=init := rfl
  rw [haentry] at haGlobal
  let actualGate := ar.relocate 7 atime
  have haRun : machineSteps (sumWordsZeroPrefix++tail) o 7 init=some actualGate := by
    simpa only [afterFill,sumWordsZeroPrefix,List.append_assoc] using haGlobal
  obtain ⟨apc,ah,a8,a12,_,ai,aa,ao,aq,ahist,acost⟩ := appendGateResult_frame af n G (by omega) ⟨0,0,0⟩
  have alow (i : ℕ) (hi : i<32) (h8 : i≠8) (h9 : i≠9) (h10 : i≠10)
      (h11 : i≠11) (h12 : i≠12) (h14 : i≠14) : actualGate.memory i=af.memory i := by
    change ar.memory i=af.memory i
    rw [appendGateResult_memory af n G ⟨0,0,0⟩ i h8 h9 h10 h11 h12 h14,
      storeWordsMemory_outside _ _ _ _ (Or.inl (by omega))]
  have am (i : ℕ) (hi : i∉sumWordsInitScratch) :
      actualGate.memory i=storeWordsMemory s.memory G [0,0,0] i := by
    simp only [sumWordsInitScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    obtain ⟨h4,h5,h6,h7,h8,h9,h10,h11,h12,h14⟩ := hi
    change ar.memory i=_
    rw [appendGateResult_memory af n G ⟨0,0,0⟩ i h8 h9 h10 h11 h12 h14]
    apply storeWordsMemory_congr_at
    simp [af,init,sumWordsZeroInitResult,MachineState.write,h4,h5,h6,h9,h10,h11,h14]
  have a4 : actualGate.memory 4=B := by
    rw [alow 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hB
  have a5 : actualGate.memory 5=T := by
    rw [alow 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hT
  have a6 : actualGate.memory 6=n := by
    rw [alow 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hn
  let ff := {actualGate with pc:=0,elapsed:=0}
  have hfillEntry : fillEntry ff B T n=ff := by
    rw [← a4,← a5,← a6]
    exact fillEntry_eq_self ff rfl ah
  obtain ⟨fr,hfrun,fpc,fh,_,_,_,_,fi,fa,fo,fq,fhist,ftable,fmem,foutside,fcost⟩ :=
    machineSteps_fill_spec [] o ff B T n cap hbase (by omega) (by omega)
  rw [hfillEntry] at hfrun
  simp only [List.append_nil] at hfrun
  let pre := sumWordsZeroInitInstructions++relocateProgram 7 appendGatePrefix
  have hpre : pre.length=14 := by decide
  obtain ⟨ftime,hfGlobal,hfReloc⟩ := machineSteps_relocate pre fillPrefix afterFill 14 hpre o
    (5*B+2) ff fr hfrun actualGate.elapsed
  have hfentry : ff.relocate 14 actualGate.elapsed=actualGate := by
    have hpc : actualGate.pc=14 := by change 7+ar.pc=14; change ar.pc=7 at apc; omega
    change {actualGate with pc:=14}=actualGate
    rw [← hpc]
  rw [hfentry] at hfGlobal
  let result := fr.relocate 14 ftime
  have hfRun : machineSteps (sumWordsZeroPrefix++tail) o (5*B+2) actualGate=some result := by
    simpa only [pre,afterFill,sumWordsZeroPrefix,List.append_assoc] using hfGlobal
  have fm (i : ℕ) (hi : i∉sumWordsInitScratch) (hout : i<T ∨ T+B ≤ i)
      (hrec : i<G ∨ G+3 ≤ i) : result.memory i=s.memory i := by
    have hr : i < 4 ∨ 7 < i := by
      simp only [sumWordsInitScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
      omega
    change fr.memory i=s.memory i
    rw [foutside i hr hout]
    change actualGate.memory i=s.memory i
    rw [am i hi,storeWordsMemory_outside _ _ _ _ (by simpa using hrec)]
  refine ⟨result,?_,?_,fh,?_,?_,ftable,?_,fi.trans ai,fa.trans aa,fo.trans ao,fq.trans aq,
    fhist.trans ahist,fm,?_⟩
  · rw [show 5*B+16=7+(7+(5*B+2)) by omega,machineSteps_add,hinit,Option.bind_some,
      machineSteps_add,haRun,Option.bind_some]
    exact hfRun
  · change 14+fr.pc=20
    rw [fpc]
  · change fr.memory 8=n+1
    rw [foutside 8 (Or.inr (by decide)) (Or.inl (by omega))]
    exact a8
  · change fr.memory 12=G+3
    rw [foutside 12 (Or.inr (by decide)) (Or.inl (by omega))]
    exact a12
  · intro i
    change fr.memory (G+i.val)=0
    rw [foutside _ (Or.inr (by omega)) (Or.inr (by omega))]
    change actualGate.memory (G+i.val)=0
    rw [am _ (not_mem_sumWordsInitScratch _ (by omega))]
    have hg := storeWordsMemory_get s.memory G [0,0,0] i
    fin_cases i <;> exact hg
  · have hK := wordLength_pos cap
    have hBC := wordLength_mono (show B ≤ cap by omega)
    have hTC := wordLength_mono (show T ≤ cap by omega)
    have hnW := wordLength_mono (show n ≤ cap by omega)
    have hc := appendGateCost_le n G ⟨0,0,0⟩ cap (by omega) (by omega) (by simp) (by simp) (by simp)
    have hinitCost : sumWordsZeroInitCost s ≤ 92*wordLength cap := by
      simp only [sumWordsZeroInitCost,hn,hB,hT]
      omega
    change ar.elapsed=0+appendGateCost n G ⟨0,0,0⟩ at acost
    change atime+0 ≤ s.elapsed+sumWordsZeroInitCost s+ar.elapsed+7*(3*wordLength 7) at haReloc
    change fr.elapsed ≤ 0+100*(B+1)*wordLength cap at fcost
    change ftime+0 ≤ atime+fr.elapsed+(5*B+2)*(3*wordLength 14) at hfReloc
    rw [show wordLength 7=3 from rfl] at haReloc
    rw [show wordLength 14=4 from rfl] at hfReloc
    have hBW := Nat.le_mul_of_pos_right B hK
    change ftime ≤ _
    nlinarith only [hK,hBW,hinitCost,hc,acost,haReloc,fcost,hfReloc]

/-- Actual repeated addition computes the one-past input pointer, then restores the real term count. -/
theorem machineSteps_sumWords_pointer_loop (tail : Program) (o : Oracle) (s : MachineState)
    (count pointer B cap : ℕ) (hp : s.pc=4) (hh : s.halted=false)
    (hc : s.memory 13=count) (hptr : s.memory 15=pointer) (hB : s.memory 20=B) (hone : s.memory 22=1)
    (hcC : count ≤ cap) (hBC : B ≤ cap) (htotal : s.memory 18 ≤ cap)
    (hend : pointer+count*B ≤ cap) :
    ∃ result, machineSteps (sumWordsMachinePrefix++tail) o (4*count+2) s=some result ∧
      result.pc=9 ∧ result.halted=false ∧ result.memory 13=s.memory 18 ∧
      result.memory 15=pointer+count*B ∧
      (∀ i, i≠13 → i≠15 → result.memory i=s.memory i) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed ≤ s.elapsed+200*(count+1)*wordLength cap := by
  induction count generalizing s pointer with
  | zero =>
    let result := sumWordsPointerFinishResult s
    have hr := machineSteps_sumWords_pointer_finish tail o s hp hh hc
    refine ⟨result,hr,rfl,hh,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
    · simp [result,sumWordsPointerFinishResult,MachineState.write]
    · simpa [result,sumWordsPointerFinishResult,MachineState.write] using hptr
    · intro i hi _
      simp [result,sumWordsPointerFinishResult,MachineState.write,hi]
    · have h1 := wordLength_mono htotal
      have hK := wordLength_pos cap
      change s.elapsed+36+wordLength (s.memory 18) ≤ _
      simp only [Nat.zero_add,Nat.mul_one]
      omega
  | succ count ih =>
    let r := sumWordsPointerIterationResult s
    have hr : machineSteps (sumWordsMachinePrefix++tail) o 4 s=some r :=
      machineSteps_sumWords_pointer_iteration tail o s hp hh (by omega) hone
    have rm (i : ℕ) (hi13 : i≠13) (hi15 : i≠15) : r.memory i=s.memory i := by
      simp [r,sumWordsPointerIterationResult,MachineState.write,hi13,hi15]
    obtain ⟨result,hresult,hpc,hhalt,h13,h15,hmem,hi,ha,ho,hq,hhist,hcost⟩ :=
      ih r (pointer+B) rfl hh
        (by simp [r,sumWordsPointerIterationResult,MachineState.write,hc])
        (by simp [r,sumWordsPointerIterationResult,MachineState.write,hptr,hB])
        ((rm 20 (by decide) (by decide)).trans hB) ((rm 22 (by decide) (by decide)).trans hone)
        (by omega) (by rw [rm 18 (by decide) (by decide)]; exact htotal)
        (by rw [Nat.succ_mul] at hend; omega)
    refine ⟨result,?_,hpc,hhalt,?_,?_,?_,hi,ha,ho,hq,hhist,?_⟩
    · rw [show 4*(count+1)+2=4+(4*count+2) by omega,machineSteps_add,hr,Option.bind_some]
      exact hresult
    · exact h13.trans (rm 18 (by decide) (by decide))
    · rw [h15,Nat.succ_mul]
      omega
    · intro i hi13 hi15
      exact (hmem i hi13 hi15).trans (rm i hi13 hi15)
    · have h1 := wordLength_mono hcC
      have h2 := wordLength_mono (show pointer ≤ cap by omega)
      have h3 := wordLength_mono hBC
      have hK := wordLength_pos cap
      have hiter : sumWordsPointerIterationCost s ≤ 75*wordLength cap := by
        simp only [sumWordsPointerIterationCost,hc,hptr,hB]
        omega
      change result.elapsed ≤ s.elapsed+sumWordsPointerIterationCost s+200*(count+1)*wordLength cap at hcost
      nlinarith only [hcost,hiter]

/-- Positive-width entry derives its pointer from actual n and B, rather than accepting a product register. -/
theorem machineSteps_sumWords_header (tail : Program) (o : Oracle) (s : MachineState)
    (count L B cap : ℕ) (hp : s.pc=0) (hh : s.halted=false)
    (hn : s.memory 18=count) (hL : s.memory 19=L) (hB : s.memory 20=B)
    (hpos : 0 < B) (hBC : B ≤ cap) (hend : L+count*B ≤ cap) :
    ∃ result, machineSteps (sumWordsMachinePrefix++tail) o (4*count+6) s=some result ∧
      result.pc=9 ∧ result.halted=false ∧ result.memory 13=count ∧ result.memory 15=L+count*B ∧
      (∀ i, i≠13 → i≠15 → i≠22 → result.memory i=s.memory i) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed ≤ s.elapsed+300*(count+1)*wordLength cap := by
  let positive := {s with pc:=1,elapsed:=s.elapsed+17+wordLength (s.memory 20)}
  let initialized := sumWordsPointerInitResult positive
  have hfirst := machineSteps_sumWords_width_pos tail o s hp hh (by omega)
  have hinit := machineSteps_sumWords_pointer_init tail o positive rfl hh
  have im (i : ℕ) (hi13 : i≠13) (hi15 : i≠15) (hi22 : i≠22) : initialized.memory i=s.memory i := by
    simp [initialized,positive,sumWordsPointerInitResult,MachineState.write,hi13,hi15,hi22]
  have hcountC : count ≤ cap := by
    have h := Nat.le_mul_of_pos_right count hpos
    omega
  obtain ⟨result,hr,hpc,hhalt,h13,h15,hmem,hi,ha,ho,hq,hhist,hcost⟩ :=
    machineSteps_sumWords_pointer_loop tail o initialized count L B cap rfl hh
      (by simp [initialized,positive,sumWordsPointerInitResult,MachineState.write,hn])
      (by simp [initialized,positive,sumWordsPointerInitResult,MachineState.write,hL])
      ((im 20 (by decide) (by decide) (by decide)).trans hB) rfl hcountC hBC
      (by rw [im 18 (by decide) (by decide) (by decide),hn]; exact hcountC) hend
  refine ⟨result,?_,hpc,hhalt,?_,h15,?_,hi,ha,ho,hq,hhist,?_⟩
  · rw [show 4*count+6=1+(3+(4*count+2)) by omega,machineSteps_add,hfirst,Option.bind_some,
      machineSteps_add,hinit,Option.bind_some]
    exact hr
  · exact h13.trans ((im 18 (by decide) (by decide) (by decide)).trans hn)
  · intro i hi13 hi15 hi22
    exact (hmem i hi13 hi15).trans (im i hi13 hi15 hi22)
  · have h1 := wordLength_mono hcountC
    have h2 := wordLength_mono (show L ≤ cap by omega)
    have h3 := wordLength_mono hBC
    have hK := wordLength_pos cap
    change result.elapsed ≤ s.elapsed+17+wordLength (s.memory 20)+42+wordLength (s.memory 18)+
      wordLength (s.memory 19)+200*(count+1)*wordLength cap at hcost
    rw [hB,hn,hL] at hcost
    nlinarith only [hcost,h1,h2,h3,hK,Nat.zero_le (count*wordLength cap)]

end Autoformalization.ReLUQuadrature
