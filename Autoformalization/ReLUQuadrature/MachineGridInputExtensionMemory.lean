module

public import Autoformalization.ReLUQuadrature.MachineGridInputExtensionSteps

/-! Literal memory and control observations of the actual grid-input preparation states. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def gridInputExtensionScratch : List ℕ := [4,5,6,7,8,9,10,11,12,14,16,17]

def gridInputExtensionAppendState (s : MachineState) (elapsed : ℕ) : MachineState :=
  (appendGateResult {gridInputExtensionSetupResult s with pc:=0} (s.memory 8) (s.memory 12) ⟨0,0,0⟩).relocate 6 elapsed

def gridInputExtensionFilledState (s : MachineState) (ea ef : ℕ) : MachineState :=
  let frame := {gridInputExtensionFillSetupResult (gridInputExtensionAppendState s ea) with pc:=0}
  (fillState (fillStoredFrame frame (s.memory 20-s.memory 0) (s.memory 5) (s.memory 8))
    6 0 (s.memory 5+(s.memory 20-s.memory 0)) (s.memory 8) 0).relocate 16 ef

def gridInputExtensionReadyState (s : MachineState) (ea ef : ℕ) : MachineState :=
  gridInputExtensionRangeSetupResult (gridInputExtensionFilledState s ea ef)

theorem gridInputExtensionSetup_memory (s : MachineState) (a : ℕ) (ha : a ∉ [9,10,11,14,16,17]) :
    (gridInputExtensionSetupResult s).memory a=s.memory a := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
  rcases ha with ⟨h9,h10,h11,h14,h16,h17⟩
  simp [gridInputExtensionSetupResult,MachineState.write,h9,h10,h11,h14,h16,h17]

theorem gridInputExtensionAppend_memory (s : MachineState) (e a : ℕ) (ha : a ∉ [8,9,10,11,12,14]) :
    (gridInputExtensionAppendState s e).memory a=storeWordsMemory (gridInputExtensionSetupResult s).memory (s.memory 12) [0,0,0] a := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
  exact appendGateResult_memory _ _ _ _ _ ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2

theorem gridInputExtensionAppend_controls (s : MachineState) (e : ℕ) (hG : 32≤s.memory 12) :
    let r := gridInputExtensionAppendState s e
    r.memory 0=s.memory 0 ∧ r.memory 16=s.memory 5 ∧ r.memory 20=s.memory 20 ∧
    r.memory 8=s.memory 8+1 ∧ r.memory 12=s.memory 12+3 ∧ r.memory 17=s.memory 8 := by
  have hc (a : ℕ) (ha : a<32) (hn : a ∉ [8,9,10,11,12,14]) :
      (gridInputExtensionAppendState s e).memory a=(gridInputExtensionSetupResult s).memory a := by
    rw [gridInputExtensionAppend_memory _ _ _ hn,storeWordsMemory_outside _ _ _ _ (Or.inl (by omega))]
  have hf := appendGateResult_frame {gridInputExtensionSetupResult s with pc:=0} (s.memory 8) (s.memory 12) hG ⟨0,0,0⟩
  refine ⟨?_,?_,?_,hf.2.2.1,hf.2.2.2.1,?_⟩
  all_goals rw [hc _ (by decide) (by decide)]; simp [gridInputExtensionSetupResult,MachineState.write]

theorem gridInputExtensionFilled_memory (s : MachineState) (ea ef a : ℕ) (ha : a ∉ [4,5,6,7]) :
    (gridInputExtensionFilledState s ea ef).memory a=
      storeWordsMemory (gridInputExtensionAppendState s ea).memory (s.memory 5)
        (List.replicate (s.memory 20-s.memory 0) (s.memory 8)) a := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
  simp only [gridInputExtensionFilledState,MachineState.relocate,fillState,fillStoredFrame,
    ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,↓reduceIte]
  apply storeWordsMemory_congr_at
  simp [gridInputExtensionFillSetupResult,MachineState.write,ha.1,ha.2.1,ha.2.2.1]

theorem gridInputExtensionReady_controls (s : MachineState) (ea ef : ℕ)
    (hG : 32≤s.memory 12) (hO : 32≤s.memory 5) :
    let r := gridInputExtensionReadyState s ea ef
    r.pc=24 ∧ r.halted=false ∧ r.memory 4=s.memory 0 ∧
    r.memory 5=s.memory 5+(s.memory 20-s.memory 0) ∧ r.memory 6=0 ∧
    r.memory 8=s.memory 8+1 ∧ r.memory 12=s.memory 12+3 := by
  have hc := gridInputExtensionAppend_controls s ea hG
  have hf (a : ℕ) (ha : a<32) (hn : a ∉ [4,5,6,7]) :
      (gridInputExtensionFilledState s ea ef).memory a=(gridInputExtensionAppendState s ea).memory a := by
    rw [gridInputExtensionFilled_memory _ _ _ _ hn,storeWordsMemory_outside _ _ _ _ (Or.inl (by omega))]
  refine ⟨rfl,rfl,?_,rfl,rfl,?_,?_⟩
  all_goals simp only [gridInputExtensionReadyState,gridInputExtensionRangeSetupResult,MachineState.write]; norm_num only
  · rw [hf 0 (by decide) (by decide)]; exact hc.1
  · rw [hf 8 (by decide) (by decide)]; exact hc.2.2.2.1
  · rw [hf 12 (by decide) (by decide)]; exact hc.2.2.2.2.1

theorem not_mem_gridInputExtensionScratch (a : ℕ) (ha : 32≤a) : a ∉ gridInputExtensionScratch := by
  simp only [gridInputExtensionScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
  omega

theorem gridInputExtensionReady_memory (s : MachineState) (ea ef a : ℕ) (ha : a ∉ gridInputExtensionScratch) :
    (gridInputExtensionReadyState s ea ef).memory a=
      storeWordsMemory (storeWordsMemory s.memory (s.memory 12) [0,0,0]) (s.memory 5)
        (List.replicate (s.memory 20-s.memory 0) (s.memory 8)) a := by
  simp only [gridInputExtensionScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
  rcases ha with ⟨h4,h5,h6,h7,h8,h9,h10,h11,h12,h14,h16,h17⟩
  simp only [gridInputExtensionReadyState,gridInputExtensionRangeSetupResult,MachineState.write,h4,h6,↓reduceIte]
  rw [gridInputExtensionFilled_memory _ _ _ _ (by simp [h4,h5,h6,h7])]
  apply storeWordsMemory_congr_at
  rw [gridInputExtensionAppend_memory _ _ _ (by simp [h8,h9,h10,h11,h12,h14])]
  apply storeWordsMemory_congr_at
  exact gridInputExtensionSetup_memory s a (by simp [h9,h10,h11,h14,h16,h17])

theorem gridInputExtensionReady_streams (s : MachineState) (ea ef : ℕ) :
    let r := gridInputExtensionReadyState s ea ef
    r.input=s.input ∧ r.answer=s.answer ∧ r.outputRev=s.outputRev ∧ r.queryRev=s.queryRev ∧ r.queriesRev=s.queriesRev :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem gridInputExtensionReady_outside (s : MachineState) (ea ef a : ℕ) (ha : a ∉ gridInputExtensionScratch)
    (hO : a<s.memory 5 ∨ s.memory 5+(s.memory 20-s.memory 0)≤a)
    (hG : a<s.memory 12 ∨ s.memory 12+3≤a) : (gridInputExtensionReadyState s ea ef).memory a=s.memory a := by
  rw [gridInputExtensionReady_memory _ _ _ _ ha,storeWordsMemory_outside _ _ _ _ (by simpa using hO),
    storeWordsMemory_outside _ _ _ _ (by simpa using hG)]

theorem gridInputExtensionReady_padding (s : MachineState) (ea ef : ℕ) (hO : 32≤s.memory 5)
    (i : Fin (s.memory 20-s.memory 0)) :
    (gridInputExtensionReadyState s ea ef).memory (s.memory 5+i.val)=s.memory 8 := by
  rw [gridInputExtensionReady_memory _ _ _ _ (not_mem_gridInputExtensionScratch _ (by omega))]
  simpa using storeWordsMemory_get (storeWordsMemory s.memory (s.memory 12) [0,0,0]) (s.memory 5)
    (List.replicate (s.memory 20-s.memory 0) (s.memory 8)) ⟨i.val,by simp⟩

theorem gridInputExtensionReady_record (s : MachineState) (ea ef : ℕ) (hG : 32≤s.memory 12)
    (hOG : s.memory 5+(s.memory 20-s.memory 0)≤s.memory 12) (i : Fin 3) :
    (gridInputExtensionReadyState s ea ef).memory (s.memory 12+i.val)=0 := by
  rw [gridInputExtensionReady_memory _ _ _ _ (not_mem_gridInputExtensionScratch _ (by omega)),
    storeWordsMemory_outside _ _ _ _ (Or.inr (by simp only [List.length_replicate]; omega))]
  have h := storeWordsMemory_get s.memory (s.memory 12) [0,0,0] i
  fin_cases i <;> simpa using h

end Autoformalization.ReLUQuadrature
