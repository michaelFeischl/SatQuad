module

public import Autoformalization.ReLUQuadrature.MachineWorkspaceLayoutCost
import Mathlib.Tactic.ClearExcept

/-! Actual fixed-program allocation of all compiler buffer addresses from parsed source headers. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def workspaceLayoutScratch : List ℕ := [4,5,6,7,8,12,21,23,30]

/-- The program physically stores thirteen workspace addresses; no metadata is supplied as advice. -/
theorem machineSteps_workspaceLayout (tail : Program) (o : Oracle) (s : MachineState)
    (E w B p m cap : ℕ) (hpc : s.pc=0) (hh : s.halted=false)
    (h31 : s.memory 31=E) (h21 : s.memory 21=E+8) (h22 : s.memory 22=1)
    (h19 : s.memory 19=w*B) (h20 : s.memory 20=B) (h2 : s.memory 2=p) (h0 : s.memory 0=m)
    (hE : 32≤E) (hcap : (compilerWorkspace E w B p).gates≤cap) (hmcap : m≤cap) :
    ∃ result, machineSteps (workspaceLayoutPrefix++tail) o 77 s=some result ∧
      result.pc=34 ∧ result.halted=false ∧
      result.memory 21=E+21 ∧ result.memory 5=(compilerWorkspace E w B p).inputWords ∧
      result.memory 23=(compilerWorkspace E w B p).accA ∧
      result.memory 30=(compilerWorkspace E w B p).magnitudeBits ∧
      result.memory 12=(compilerWorkspace E w B p).gates ∧ result.memory 8=m ∧
      (∀ i : Fin 13, result.memory (E+8+i.val)=(compilerAddressWords (compilerWorkspace E w B p))[i.val]'i.isLt) ∧
      (∀ a, a∉workspaceLayoutScratch → (a<E+8 ∨ E+21≤a) → result.memory a=s.memory a) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed≤s.elapsed+20000*wordLength cap := by
  rw [compilerWorkspace_gates] at hcap
  let before := workspaceLayoutBeforeResult s
  let V := E+64+3*(w*B)+B
  let A := E+64+3*(w*B)+9*B
  have bc := workspaceLayoutBefore_controls s E w B hE h31 h21 h19 h20
  have bkeep (a : ℕ) (ha : a<32) (hn : a∉workspaceLayoutBeforeScratch) : before.memory a=s.memory a := bc.2.2.2.2.2.2.2 a ha hn
  let localFrame := {before with pc:=0,elapsed:=0}
  obtain ⟨r,hr,rpc,rhh,r4,r5,r6,r7,r20,rcells,rframe,ri,ra,ro,rq,rhist,rcost⟩ :=
    machineSteps_strideFill [] o localFrame 8 (E+11) V B cap rfl (by exact hh)
      bc.2.2.1 bc.2.2.2.1 bc.2.2.2.2.1 ((bkeep 20 (by decide) (by decide)).trans h20)
      (by omega) (by omega) (by dsimp [V]; omega)
  simp only [List.append_nil] at hr
  change machineSteps strideFillPrefix o 50 localFrame=some r at hr
  obtain ⟨elapsed,hrel,hrelcost⟩ := machineSteps_relocate workspaceLayoutBeforeStride strideFillPrefix
    (workspaceLayoutFinish++tail) 15 workspaceLayoutBeforeStride_length o 50 localFrame r hr before.elapsed
  have hentry : localFrame.relocate 15 before.elapsed=before := rfl
  rw [hentry] at hrel
  let ready := r.relocate 15 elapsed
  have readyPc : ready.pc=22 := by change 15+r.pc=22; omega
  have ready5 : ready.memory 5=E+19 := by change r.memory 5=_; omega
  have ready6 : ready.memory 6=A := by change r.memory 6=_; dsimp [A,V] at *; omega
  have readyKeep (a : ℕ) (ha : a<32) (hn : a∉workspaceLayoutBeforeScratch) (h7 : a≠7) :
      ready.memory a=s.memory a := by
    have h47 : a<4 ∨ 7<a := by
      simp only [workspaceLayoutBeforeScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
      omega
    change r.memory a=_
    rw [rframe a h47 (Or.inl (by omega))]
    exact bkeep a ha hn
  have ready22 : ready.memory 22=1 := (readyKeep 22 (by decide) (by decide) (by decide)).trans h22
  have ready31 : ready.memory 31=E := (readyKeep 31 (by decide) (by decide) (by decide)).trans h31
  have ready2 : ready.memory 2=p := (readyKeep 2 (by decide) (by decide) (by decide)).trans h2
  have ready0 : ready.memory 0=m := (readyKeep 0 (by decide) (by decide) (by decide)).trans h0
  let result := workspaceLayoutFinishResult ready
  have fin := workspaceLayoutFinish_controls ready (E+19) (by omega) ready5
  have finRun := machineSteps_workspaceLayout_finish
    (workspaceLayoutBeforeStride++relocateProgram 15 strideFillPrefix) tail
    (by simp [workspaceLayoutBeforeStride_length,strideFillPrefix,relocateProgram]) o ready readyPc rhh ready22 (by omega)
  have strideHeap (a : ℕ) (ha : 32≤a) :
      ready.memory a=storeWordsMemory before.memory (E+11) (strideWords 8 V B) a := by
    change r.memory a=_
    by_cases hout : a<E+11 ∨ E+19≤a
    · rw [storeWordsMemory_outside _ _ _ _ (by simpa only [strideWords_length] using hout)]
      exact rframe a (Or.inr (by clear * - ha; omega)) (by clear * - hout; omega)
    · have hj : a-(E+11)<8 := by clear * - hout; omega
      have haeq : E+11+(a-(E+11))=a := by clear * - hout; omega
      have hc := rcells ⟨a-(E+11),hj⟩
      have hs := storeWordsMemory_get before.memory (E+11) (strideWords 8 V B)
        ⟨a-(E+11),by rw [strideWords_length]; exact hj⟩
      rw [strideWords_get 8 V B ⟨a-(E+11),hj⟩] at hs
      simp only [haeq] at hc hs
      exact hc.trans hs.symm
  have heap (a : ℕ) (ha : 32≤a) :
      result.memory a=storeWordsMemory s.memory (E+8) (compilerAddressWords (compilerWorkspace E w B p)) a := by
    rw [workspaceLayoutFinish_heap ready (E+19) a (by clear * - hE; omega) ready5 ha,ready6,ready2]
    rw [compilerAddressWords_phases,storeWordsMemory_append,storeWordsMemory_append]
    simp only [List.length_append,List.length_cons,List.length_nil,strideWords_length]
    change storeWordsMemory ready.memory (E+19) [A,A+p+1] a=
      storeWordsMemory (storeWordsMemory (storeWordsMemory s.memory (E+8)
        [E+64,E+64+w*B,E+64+2*(w*B)]) (E+11) (strideWords 8 V B)) (E+19) [A,A+p+1] a
    apply storeWordsMemory_congr_at
    rw [strideHeap a ha]
    apply storeWordsMemory_congr_at
    exact workspaceLayoutBefore_heap s E w B a ha hE h31 h21 h19
  have frame (a : ℕ) (hn : a∉workspaceLayoutScratch) (hout : a<E+8 ∨ E+21≤a) :
      result.memory a=s.memory a := by
    by_cases ha : 32≤a
    · rw [heap a ha,storeWordsMemory_outside _ _ _ _ (by simpa only [compilerAddressWords_length] using hout)]
    · have hf : a∉workspaceLayoutFinishScratch := by
        simp only [workspaceLayoutScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
        simp only [workspaceLayoutFinishScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
        tauto
      rw [fin.2.2.2.2.2.2.2.2 a (by omega) hf]
      apply readyKeep a (by omega)
      · simp only [workspaceLayoutScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
        simp only [workspaceLayoutBeforeScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
        tauto
      · simp only [workspaceLayoutScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
        tauto
  have fs := workspaceLayoutFinish_streams ready
  have bs := workspaceLayoutBefore_streams s
  refine ⟨result,?_,fin.1,?_,?_,?_,?_,?_,?_,?_,?_,frame,
    fs.1.trans (ri.trans bs.1),fs.2.1.trans (ra.trans bs.2.1),fs.2.2.1.trans (ro.trans bs.2.2.1),
    fs.2.2.2.1.trans (rq.trans bs.2.2.2.1),fs.2.2.2.2.trans (rhist.trans bs.2.2.2.2),?_⟩
  · have hbRun := machineSteps_workspaceLayout_before tail o s hpc hh h22 (by omega)
    have hrRun : machineSteps (workspaceLayoutPrefix++tail) o 50 before=some ready := by
      simpa only [workspaceLayoutPrefix,List.append_assoc] using hrel
    have hfRun : machineSteps (workspaceLayoutPrefix++tail) o 12 ready=some result := by
      simpa only [workspaceLayoutPrefix,List.append_assoc] using finRun
    rw [show 77=15+(50+12) from rfl,machineSteps_add,hbRun,Option.bind_some,
      machineSteps_add,hrRun,Option.bind_some]
    exact hfRun
  · exact fin.2.1.trans rhh
  · simpa using fin.2.2.1
  · simpa only [ready31,compilerWorkspace] using fin.2.2.2.2.2.2.1
  · rw [fin.2.2.2.2.2.2.2.2 23 (by decide) (by decide)]
    change r.memory 23=_
    rw [rframe 23 (by omega) (Or.inl (by omega))]
    have h23 := bc.2.2.2.2.2.2.1
    change before.memory 23=V at h23
    rw [h23]
    dsimp [V,compilerWorkspace]
    ring
  · rw [fin.2.2.2.2.2.1,ready6]
    dsimp [A,compilerWorkspace]
    ring
  · rw [fin.2.2.2.2.1,ready6,ready2,compilerWorkspace_gates]
  · exact fin.2.2.2.2.2.2.2.1.trans ready0
  · intro i
    rw [heap _ (by clear * - hE; omega)]
    exact storeWordsMemory_get s.memory (E+8) (compilerAddressWords (compilerWorkspace E w B p)) i
  · have hbCost := workspaceLayoutBefore_cost s E w B cap hE h31 h21 h19 h20 (by clear * - hcap; omega)
    have hfCost := workspaceLayoutFinish_cost ready (E+19) A E p m cap (by clear * - hE; omega) ready5 ready6 ready31
      ready2 ready0 (by clear * - hcap; omega) (by clear * - hcap; dsimp [A]; omega)
      (by clear * - hcap; omega) hmcap
    change before.elapsed≤s.elapsed+400*wordLength cap at hbCost
    change r.elapsed≤0+150*(8+1)*wordLength cap at rcost
    change elapsed+0≤before.elapsed+r.elapsed+50*(3*wordLength 15) at hrelcost
    rw [show wordLength 15=4 from rfl] at hrelcost
    change result.elapsed≤ready.elapsed+300*wordLength cap at hfCost
    have hW := wordLength_pos cap
    change result.elapsed≤_
    change result.elapsed≤elapsed+300*wordLength cap at hfCost
    clear * - hbCost hfCost rcost hrelcost hW
    omega

end Autoformalization.ReLUQuadrature
