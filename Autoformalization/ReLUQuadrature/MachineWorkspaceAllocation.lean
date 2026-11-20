module

public import Autoformalization.ReLUQuadrature.MachineWorkspaceProduct
public import Autoformalization.ReLUQuadrature.MachineWorkspaceLayout
public import Autoformalization.ReLUQuadrature.MachineComputeWidthNetwork

/-! Actual source-header product, metadata stores and complete workspace address allocation. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def workspaceAllocationPrefix : Program := workspaceProductPrefix++
  relocateProgram 20 workspaceHeaderPrefix++relocateProgram 40 workspaceLayoutPrefix

def workspaceAllocationScratch : List ℕ := [4,5,6,7,8,12,19,21,22,23,24,25,26,27,30,31]

theorem workspaceAllocationPrefix_length : workspaceAllocationPrefix.length=74 := by
  simp [workspaceAllocationPrefix,workspaceProductPrefix_length,workspaceHeaderPrefix_length,
    workspaceLayoutPrefix_length]

/-- Only actual source headers are supplied; the product and all21 metadata cells are executed. -/
theorem machineSteps_workspaceAllocation (tail : Program) (o : Oracle) (s : MachineState)
    (Φ : Network) (m k : ℕ) (hk : k≤m) (hp : s.pc=0) (hh : s.halted=false)
    (h0 : s.memory 0=m) (h1 : s.memory 1=k) (h2 : s.memory 2=Φ.p)
    (h3 : s.memory 3=Φ.f.val) (h13 : s.memory 13=Φ.depth)
    (h14 : s.memory 14=Φ.maxWidth) (h20 : s.memory 20=Φ.B m)
    (h30 : s.memory 30=32+Φ.layers.parameterWords.length) :
    ∃ steps result, steps≤120*Φ.S m ∧
      machineSteps (workspaceAllocationPrefix++tail) o steps s=some result ∧
      result.pc=74 ∧ result.halted=false ∧
      result.memory 5=(Φ.compilerWorkspace m).inputWords ∧ result.memory 8=m ∧
      result.memory 12=(Φ.compilerWorkspace m).gates ∧
      result.memory 21=(Φ.compilerWorkspace m).metadata+21 ∧
      result.memory 23=(Φ.compilerWorkspace m).accA ∧
      result.memory 30=(Φ.compilerWorkspace m).magnitudeBits ∧
      result.memory 31=(Φ.compilerWorkspace m).metadata ∧
      (∀ i : Fin 21, result.memory ((Φ.compilerWorkspace m).metadata+i.val)=
        (workspaceHeaderWords s++compilerAddressWords (Φ.compilerWorkspace m))[i.val]'i.isLt) ∧
      (∀ a, a∉workspaceAllocationScratch →
        (a<(Φ.compilerWorkspace m).metadata ∨ (Φ.compilerWorkspace m).metadata+21≤a) →
          result.memory a=s.memory a) ∧
      (∀ i : Fin 4, result.memory i.val=s.memory i.val) ∧
      (∀ a∈[13,14,20], result.memory a=s.memory a) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed≤s.elapsed+60000*Φ.S m*wordLength (1024*Φ.S m) := by
  let E := 32+Φ.layers.parameterWords.length
  let cap := 1024*Φ.S m
  have hE : 32≤E := by omega
  have hS := Φ.S_pos m
  have hmS := Φ.m_le_S m
  have hBS := Φ.B_le_S m
  have hpS := Φ.p_le_S m
  have hdS := Φ.depth_le_S m
  have hwS := Φ.maxWidth_le_S m
  have hfS : Φ.f.val≤Φ.S m := by have hf := Φ.f.isLt; omega
  have hSC : Φ.S m≤cap := by dsimp [cap]; omega
  have hEC : E+8≤cap := by
    have hparam := Φ.parameterWords_length_le_S m
    dsimp [E,cap]
    omega
  have hGC : (compilerWorkspace E Φ.maxWidth (Φ.B m) Φ.p).gates≤cap := by
    have hgate := Φ.compilerWorkspace_gates_le m
    change (compilerWorkspace E Φ.maxWidth (Φ.B m) Φ.p).gates≤117*Φ.S m at hgate
    dsimp only [cap]
    omega
  obtain ⟨steps,prod,hsteps,hprod,ppc,ph,p19,pframe,pi,pa,po,pq,phist,pcost⟩ :=
    machineSteps_workspaceProduct_network
      (relocateProgram 20 workspaceHeaderPrefix++relocateProgram 40 workspaceLayoutPrefix++tail)
      o s Φ m k hk hp hh h0 h1 h2 h3 h14 h20
  have pkeep (i : ℕ) (hi : i∈[0,1,2,3,13,14,20,30]) : prod.memory i=s.memory i := by
    apply pframe i
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    all_goals clear * - hi; omega
  let headerFrame := {prod with pc:=0,elapsed:=0}
  have hvalues : ∀ i∈([0,1,2,3,20,14,13] : List ℕ), headerFrame.memory i≤cap := by
    intro i hi
    change prod.memory i≤cap
    rw [pkeep i (by clear * - hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢; tauto)]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [h0,h1,h2,h3,h13,h14,h20]
    all_goals omega
  obtain ⟨head,hhead,hpc,hhhead,h21,h22,h6,h31,hcells,hframe,hi,ha,ho,hq,hhist,hcost⟩ :=
    machineSteps_workspaceHeader [] o headerFrame E cap rfl ph
      ((pkeep 30 (by simp)).trans h30) hE hEC hvalues
  simp only [List.append_nil] at hhead
  obtain ⟨headTime,hheadGlobal,hheadReloc⟩ := machineSteps_relocate workspaceProductPrefix workspaceHeaderPrefix
    (relocateProgram 40 workspaceLayoutPrefix++tail) 20 workspaceProductPrefix_length o 20
    headerFrame head hhead prod.elapsed
  have heq : headerFrame.relocate 20 prod.elapsed=prod := by
    change {prod with pc:=20}=prod
    rw [←ppc]
  rw [heq] at hheadGlobal
  let actualHead := head.relocate 20 headTime
  have actualHeadPc : actualHead.pc=40 := by change 20+head.pc=40; omega
  have hmkeep (i : ℕ) (hi32 : i<32) (h6i : i≠6) (h21i : i≠21) (h22i : i≠22) (h31i : i≠31) :
      actualHead.memory i=prod.memory i :=
    hframe i h6i h21i h22i h31i (Or.inl (by omega))
  have headWords : workspaceHeaderWords headerFrame=workspaceHeaderWords s := by
    simp only [workspaceHeaderWords]
    change [prod.memory 0,prod.memory 1,prod.memory 2,prod.memory 3,prod.memory 20,
      prod.memory 14,prod.memory 13,32]=_
    simp only [pkeep 0 (by simp),pkeep 1 (by simp),pkeep 2 (by simp),pkeep 3 (by simp),
      pkeep 20 (by simp),pkeep 14 (by simp),pkeep 13 (by simp)]
  simp only [headWords] at hcells
  let layoutFrame := {actualHead with pc:=0,elapsed:=0}
  have l19 : layoutFrame.memory 19=Φ.maxWidth*Φ.B m :=
    (hmkeep 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans p19
  have l20 : layoutFrame.memory 20=Φ.B m :=
    (hmkeep 20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((pkeep 20 (by simp)).trans h20)
  have l2 : layoutFrame.memory 2=Φ.p :=
    (hmkeep 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((pkeep 2 (by simp)).trans h2)
  have l0 : layoutFrame.memory 0=m :=
    (hmkeep 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((pkeep 0 (by simp)).trans h0)
  obtain ⟨r,hr,rpc,rh,r21,r5,r23,r30,r12,r8,rcells,rframe,ri,ra,ro,rq,rhist,rcost⟩ :=
    machineSteps_workspaceLayout [] o layoutFrame E Φ.maxWidth (Φ.B m) Φ.p m cap rfl hhhead
      h31 h21 h22 l19 l20 l2 l0 hE hGC (hmS.trans hSC)
  simp only [List.append_nil] at hr
  let pre := workspaceProductPrefix++relocateProgram 20 workspaceHeaderPrefix
  have hpre : pre.length=40 := by
    simp [pre,workspaceProductPrefix_length,workspaceHeaderPrefix_length]
  obtain ⟨elapsed,hrGlobal,hrReloc⟩ := machineSteps_relocate pre workspaceLayoutPrefix tail 40 hpre o 77
    layoutFrame r hr actualHead.elapsed
  have leq : layoutFrame.relocate 40 actualHead.elapsed=actualHead := by
    change {actualHead with pc:=40}=actualHead
    rw [←actualHeadPc]
  rw [leq] at hrGlobal
  let result := r.relocate 40 elapsed
  have frame (a : ℕ) (hs : a∉workspaceAllocationScratch) (hout : a<E ∨ E+21≤a) :
      result.memory a=s.memory a := by
    have hl : a∉workspaceLayoutScratch := by
      simp only [workspaceAllocationScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
      simp only [workspaceLayoutScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
      tauto
    have hneq : a≠4 ∧ a≠6 ∧ a≠19 ∧ a≠21 ∧ a≠22 ∧ a≠24 ∧ a≠25 ∧ a≠26 ∧ a≠27 ∧ a≠31 := by
      simp only [workspaceAllocationScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hs
      tauto
    change r.memory a=s.memory a
    rw [rframe a hl (by clear * - hout; omega)]
    change head.memory a=s.memory a
    rw [hframe a hneq.2.1 hneq.2.2.2.1 hneq.2.2.2.2.1 hneq.2.2.2.2.2.2.2.2.2 (by clear * - hout; omega)]
    exact pframe a hneq.1 hneq.2.2.1 hneq.2.2.2.2.2.1 hneq.2.2.2.2.2.2.1
      hneq.2.2.2.2.2.2.2.1 hneq.2.2.2.2.2.2.2.2.1
  have cells (i : Fin 21) : result.memory (E+i.val)=
      (workspaceHeaderWords s++compilerAddressWords (Φ.compilerWorkspace m))[i.val]'i.isLt := by
    change r.memory (E+i.val)=_
    have hbound : i.val<(workspaceHeaderWords s++compilerAddressWords (Φ.compilerWorkspace m)).length := by
      simpa only [List.length_append,compilerAddressWords_length,
        show (workspaceHeaderWords s).length=8 from rfl] using i.isLt
    by_cases hlt : i.val<8
    · have hs : E+i.val∉workspaceLayoutScratch := by
        simp only [workspaceLayoutScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
        omega
      have he := List.getElem_append_left (as:=workspaceHeaderWords s)
        (bs:=compilerAddressWords (Φ.compilerWorkspace m)) (i:=i.val) (by exact hlt) (h':=hbound)
      exact (rframe _ hs (Or.inl (by omega))).trans ((hcells ⟨i.val,hlt⟩).trans he.symm)
    · have hj : i.val-8<13 := by omega
      have he : E+8+(i.val-8)=E+i.val := by omega
      have hc := rcells ⟨i.val-8,hj⟩
      change r.memory (E+8+(i.val-8))=
        (compilerAddressWords (Φ.compilerWorkspace m))[i.val-8]'hj at hc
      have hg := List.getElem_append_right (as:=workspaceHeaderWords s)
        (bs:=compilerAddressWords (Φ.compilerWorkspace m)) (i:=i.val)
        (by exact Nat.le_of_not_gt hlt) (h₂:=hbound)
      have hm : r.memory (E+i.val)=
          (compilerAddressWords (Φ.compilerWorkspace m))[i.val-8]'hj := by
        simpa only [he] using hc
      exact hm.trans hg.symm
  have r31 : result.memory 31=E :=
    (rframe 31 (by decide) (Or.inl (by omega))).trans h31
  refine ⟨steps+97,result,?_,?_,?_,rh,r5,r8,r12,r21,r23,r30,r31,cells,frame,?_,?_,
    ri.trans (hi.trans pi),ra.trans (ha.trans pa),ro.trans (ho.trans po),rq.trans (hq.trans pq),
    rhist.trans (hhist.trans phist),?_⟩
  · omega
  · have hpRun : machineSteps (workspaceAllocationPrefix++tail) o steps s=some prod := by
      simpa only [workspaceAllocationPrefix,List.append_assoc] using hprod
    have hhRun : machineSteps (workspaceAllocationPrefix++tail) o 20 prod=some actualHead := by
      simpa only [workspaceAllocationPrefix,List.append_assoc] using hheadGlobal
    have hlRun : machineSteps (workspaceAllocationPrefix++tail) o 77 actualHead=some result := by
      simpa only [pre,workspaceAllocationPrefix,List.append_assoc] using hrGlobal
    rw [show steps+97=steps+(20+77) by omega,machineSteps_add,hpRun,Option.bind_some,
      machineSteps_add,hhRun,Option.bind_some]
    exact hlRun
  · change 40+r.pc=74
    omega
  · intro i
    apply frame _ _ (Or.inl (by omega))
    simp only [workspaceAllocationScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
    omega
  · intro a ha'
    have hlo : a<32 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at ha'; omega
    apply frame _ _ (Or.inl (by omega))
    simp only [workspaceAllocationScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha'
    omega
  · have hW := wordLength_pos cap
    have hmono := wordLength_mono hSC
    have hscaled := Nat.mul_le_mul_left (4000*Φ.S m) hmono
    change head.elapsed≤0+7000*wordLength cap at hcost
    change headTime+0≤prod.elapsed+head.elapsed+20*(3*wordLength 20) at hheadReloc
    change r.elapsed≤0+20000*wordLength cap at rcost
    change elapsed+0≤headTime+r.elapsed+77*(3*wordLength 40) at hrReloc
    rw [show wordLength 20=5 from rfl] at hheadReloc
    rw [show wordLength 40=6 from rfl] at hrReloc
    change elapsed≤s.elapsed+60000*Φ.S m*wordLength cap
    nlinarith only [pcost,hcost,hheadReloc,rcost,hrReloc,hscaled,hS,hW]

end Autoformalization.ReLUQuadrature
