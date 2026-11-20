module

public import Autoformalization.ReLUQuadrature.MachineStoreRegisters

/-! Actual compiler metadata header stores, preserving the parsed source parameter heap. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def workspaceHeaderRegisters : List ℕ := [0,1,2,3,20,14,13,6]
def workspaceHeaderWords (s : MachineState) : List ℕ :=
  [s.memory 0,s.memory 1,s.memory 2,s.memory 3,s.memory 20,s.memory 14,s.memory 13,32]
def workspaceHeaderSetup : Program := [.copy 31 30,.copy 21 30,.literal 22 1,.literal 6 32]
def workspaceHeaderPrefix : Program := workspaceHeaderSetup++storeRegistersBody workspaceHeaderRegisters

theorem workspaceHeaderPrefix_length : workspaceHeaderPrefix.length=20 := by decide

def workspaceHeaderSetupResult (s : MachineState) : MachineState :=
  { (((s.write 31 (s.memory 30)).write 21 (s.memory 30)).write 22 1).write 6 32 with
    pc:=4,elapsed:=s.elapsed+62+2*wordLength (s.memory 30) }

theorem machineSteps_workspaceHeader_setup (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (workspaceHeaderPrefix++tail) o 4 s=some (workspaceHeaderSetupResult s) := by
  simp [workspaceHeaderPrefix,workspaceHeaderSetup,workspaceHeaderSetupResult,machineSteps,machineStep,
    hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

/-- Every metadata value comes from actual preserved headers, plus the literal first-record address32. -/
theorem machineSteps_workspaceHeader (tail : Program) (o : Oracle) (s : MachineState)
    (E cap : ℕ) (hp : s.pc=0) (hh : s.halted=false) (h30 : s.memory 30=E)
    (hE : 32≤E) (hend : E+8≤cap)
    (hvalues : ∀ i ∈ ([0,1,2,3,20,14,13] : List ℕ), s.memory i≤cap) :
    ∃ result,
      machineSteps (workspaceHeaderPrefix++tail) o 20 s=some result ∧
      result.pc=20 ∧ result.halted=false ∧ result.memory 21=E+8 ∧ result.memory 22=1 ∧
      result.memory 6=32 ∧ result.memory 31=E ∧
      (∀ i : Fin 8, result.memory (E+i.val)=(workspaceHeaderWords s)[i.val]'(by exact i.isLt)) ∧
      (∀ a, a≠6 → a≠21 → a≠22 → a≠31 → (a<E ∨ E+8≤a) → result.memory a=s.memory a) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed≤s.elapsed+7000*wordLength cap := by
  let setup := workspaceHeaderSetupResult s
  let localFrame := {setup with pc:=0,elapsed:=0}
  have hlocal21 : localFrame.memory 21=E := by simp [localFrame,setup,workspaceHeaderSetupResult,MachineState.write,h30]
  have hlocal22 : localFrame.memory 22=1 := rfl
  have hmap : workspaceHeaderRegisters.map localFrame.memory=workspaceHeaderWords s := by
    simp [workspaceHeaderRegisters,workspaceHeaderWords,localFrame,setup,workspaceHeaderSetupResult,MachineState.write]
  have hvals : ∀ a ∈ workspaceHeaderRegisters, localFrame.memory a≤cap := by
    intro a ha
    simp only [workspaceHeaderRegisters,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [localFrame,setup,workspaceHeaderSetupResult,MachineState.write,↓reduceIte]
    all_goals first | exact hvalues _ (by simp) | omega
  obtain ⟨r,hr,hrpc,hrh,hrmem,hri,hra,hro,hrq,hrhist,hrcost⟩ :=
    machineSteps_storeRegisters [] o localFrame workspaceHeaderRegisters E cap rfl hh hlocal21 hlocal22 hE
      hend (by decide) hvals
  simp only [List.append_nil] at hr
  have hlen : workspaceHeaderRegisters.length=8 := rfl
  rw [hlen] at hrpc hrmem hrcost
  rw [hmap] at hrmem
  change machineSteps (storeRegistersBody workspaceHeaderRegisters) o 16 localFrame=some r at hr
  obtain ⟨e,hrel,hrelcost⟩ := machineSteps_relocate workspaceHeaderSetup
    (storeRegistersBody workspaceHeaderRegisters) tail 4 rfl o 16 localFrame r hr setup.elapsed
  have hentry : localFrame.relocate 4 setup.elapsed=setup := rfl
  rw [hentry,relocate_storeRegistersBody] at hrel
  have hframe : ∀ a, a≠21 → (a<E ∨ E+8≤a) → r.memory a=localFrame.memory a := by
    intro a ha hout
    rw [congrFun hrmem a,ite_eq_right ha]
    exact storeWordsMemory_outside localFrame.memory E (workspaceHeaderWords s) a hout
  refine ⟨r.relocate 4 e,?_,?_,hrh,?_,?_,?_,?_,?_,?_,hri,hra,hro,hrq,hrhist,?_⟩
  · rw [show 20=4+16 from rfl,machineSteps_add,machineSteps_workspaceHeader_setup tail o s hp hh,
      Option.bind_some]
    exact hrel
  · change 4+r.pc=20
    omega
  · change r.memory 21=E+8
    rw [congrFun hrmem 21,ite_eq_left rfl]
  · change r.memory 22=1
    rw [hframe 22 (by decide) (Or.inl (by omega))]
    rfl
  · change r.memory 6=32
    rw [hframe 6 (by decide) (Or.inl (by omega))]
    rfl
  · change r.memory 31=E
    rw [hframe 31 (by decide) (Or.inl (by omega))]
    simpa [localFrame,setup,workspaceHeaderSetupResult,MachineState.write] using h30
  · intro i
    change r.memory (E+i.val)=_
    rw [congrFun hrmem _,ite_eq_right (by omega)]
    exact storeWordsMemory_get localFrame.memory E (workspaceHeaderWords s) ⟨i.val,i.isLt⟩
  · intro a h6 h21 h22 h31 hout
    change r.memory a=_
    rw [hframe a h21 hout]
    simp only [localFrame,setup,workspaceHeaderSetupResult,MachineState.write,h6,h21,h22,h31,↓reduceIte]
  · have hW := wordLength_pos cap
    have hEw := wordLength_mono (show E≤cap by omega)
    change r.elapsed≤0+100*8^2*wordLength cap at hrcost
    change e+0≤setup.elapsed+r.elapsed+16*(3*wordLength 4) at hrelcost
    rw [show wordLength 4=3 from rfl] at hrelcost
    change e≤_
    change e+0≤s.elapsed+62+2*wordLength (s.memory 30)+r.elapsed+16*(3*3) at hrelcost
    rw [h30] at hrelcost
    nlinarith only [hrelcost,hrcost,hW,hEw]

end Autoformalization.ReLUQuadrature
