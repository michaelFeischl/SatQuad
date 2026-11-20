module

public import Autoformalization.ReLUQuadrature.MachineReluMaskSteps

/-! Exact frame calculations for the literal ReLU preparation states. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def reluMaskScratch : List ℕ := [4,5,6,7,8,9,10,11,12,14,16,17,18,19,21]

def reluMaskAppendState (s : MachineState) (elapsed : ℕ) : MachineState :=
  (appendGateResult {reluMaskSetupResult s with pc:=0} (s.memory 8) (s.memory 12)
    ⟨1,s.memory (s.memory 4),0⟩).relocate 10 elapsed

def reluMaskFilledState (s : MachineState) (appendElapsed fillElapsed : ℕ) : MachineState :=
  let frame := {reluMaskFillSetupResult (reluMaskAppendState s appendElapsed) with pc:=0}
  (fillState (fillStoredFrame frame (s.memory 6) (s.memory 7) (s.memory 8))
    6 0 (s.memory 7+s.memory 6) (s.memory 8) 0).relocate 20 fillElapsed

def reluMaskReadyState (s : MachineState) (appendElapsed fillElapsed : ℕ) : MachineState :=
  reluMaskAndSetupResult (reluMaskFilledState s appendElapsed fillElapsed)

theorem reluMaskSetup_memory (s : MachineState) (a : ℕ)
    (ha : a ∉ [9,10,11,14,16,17,18,19,21]) : (reluMaskSetupResult s).memory a=s.memory a := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
  rcases ha with ⟨h9,h10,h11,h14,h16,h17,h18,h19,h21⟩
  simp [reluMaskSetupResult,reluMaskSignResult,reluMaskSaveResult,MachineState.write,
    h9,h10,h11,h14,h16,h17,h18,h19,h21]

theorem reluMaskSetup_controls (s : MachineState) (hL : 32≤s.memory 4) :
    let r := reluMaskSetupResult s
    r.memory 4=s.memory 4 ∧ r.memory 6=s.memory 6 ∧ r.memory 8=s.memory 8 ∧
    r.memory 12=s.memory 12 ∧ r.memory 14=1 ∧ r.memory 9=1 ∧
    r.memory 10=s.memory (s.memory 4) ∧ r.memory 11=0 ∧
    r.memory 16=s.memory 4 ∧ r.memory 17=s.memory 5 ∧ r.memory 18=s.memory 6 ∧
    r.memory 19=s.memory 7 ∧ r.memory 21=s.memory 8 ∧
    r.elapsed=s.elapsed+reluMaskSetupCost s := by
  have ha (i : ℕ) (hi : i<32) : s.memory 4≠i := by omega
  simp [reluMaskSetupResult,reluMaskSignResult,reluMaskSaveResult,MachineState.write,
    ha 16 (by decide),ha 17 (by decide),ha 18 (by decide),ha 19 (by decide),ha 21 (by decide),
    reluMaskSetupCost]
  omega

theorem reluMaskAppend_memory (s : MachineState) (e a : ℕ)
    (ha : a ∉ [8,9,10,11,12,14]) :
    (reluMaskAppendState s e).memory a =
      storeWordsMemory (reluMaskSetupResult s).memory (s.memory 12) [1,s.memory (s.memory 4),0] a := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
  exact appendGateResult_memory _ _ _ _ _ ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2

theorem reluMaskAppend_controls (s : MachineState) (e : ℕ) (hG : 32≤s.memory 12) :
    let r := reluMaskAppendState s e
    r.memory 8=s.memory 8+1 ∧ r.memory 12=s.memory 12+3 ∧
    r.memory 16=s.memory 4 ∧ r.memory 17=s.memory 5 ∧ r.memory 18=s.memory 6 ∧
    r.memory 19=s.memory 7 ∧ r.memory 21=s.memory 8 := by
  have ha (i : ℕ) (hi : i<32) : i<s.memory 12 := by omega
  have hc (i : ℕ) (hi : i<32) (hn : i ∉ [8,9,10,11,12,14]) :
      (reluMaskAppendState s e).memory i=(reluMaskSetupResult s).memory i := by
    rw [reluMaskAppend_memory _ _ _ hn,storeWordsMemory_outside _ _ _ _ (Or.inl (ha i hi))]
  have hframe := appendGateResult_frame {reluMaskSetupResult s with pc:=0} (s.memory 8) (s.memory 12) hG
    ⟨1,s.memory (s.memory 4),0⟩
  refine ⟨hframe.2.2.1,hframe.2.2.2.1,?_,?_,?_,?_,?_⟩
  all_goals rw [hc _ (by decide) (by decide)]; simp [reluMaskSetupResult,reluMaskSignResult,reluMaskSaveResult,MachineState.write]

theorem reluMaskFilled_memory (s : MachineState) (ea ef a : ℕ) (ha : a ∉ [4,5,6,7]) :
    (reluMaskFilledState s ea ef).memory a =
      storeWordsMemory (reluMaskAppendState s ea).memory (s.memory 7) (List.replicate (s.memory 6) (s.memory 8)) a := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
  simp only [reluMaskFilledState,MachineState.relocate,fillState,fillStoredFrame,
    ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,↓reduceIte]
  apply storeWordsMemory_congr_at
  simp [reluMaskFillSetupResult,MachineState.write,ha.1,ha.2.1,ha.2.2.1]

theorem reluMaskReady_controls (s : MachineState) (ea ef : ℕ)
    (hG : 32≤s.memory 12) (hT : 32≤s.memory 7) :
    let r := reluMaskReadyState s ea ef
    r.pc=30 ∧ r.halted=false ∧ r.memory 4=s.memory 4 ∧ r.memory 5=s.memory 5 ∧
    r.memory 6=s.memory 6 ∧ r.memory 7=s.memory 7 ∧ r.memory 8=s.memory 8+1 ∧
    r.memory 12=s.memory 12+3 := by
  have hc := reluMaskAppend_controls s ea hG
  have hf (i : ℕ) (hi : i<32) (hn : i ∉ [4,5,6,7]) :
      (reluMaskFilledState s ea ef).memory i=(reluMaskAppendState s ea).memory i := by
    rw [reluMaskFilled_memory _ _ _ _ hn,storeWordsMemory_outside _ _ _ _ (Or.inl (by omega))]
  refine ⟨rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [reluMaskReadyState,reluMaskAndSetupResult,MachineState.write]; norm_num only
  · rw [hf 16 (by decide) (by decide)]; exact hc.2.2.1
  · rw [hf 17 (by decide) (by decide)]; exact hc.2.2.2.1
  · rw [hf 18 (by decide) (by decide)]; exact hc.2.2.2.2.1
  · rw [hf 19 (by decide) (by decide)]; exact hc.2.2.2.2.2.1
  · rw [hf 8 (by decide) (by decide)]; exact hc.1
  · rw [hf 12 (by decide) (by decide)]; exact hc.2.1

theorem not_mem_reluMaskScratch (a : ℕ) (ha : 32≤a) : a ∉ reluMaskScratch := by
  simp only [reluMaskScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
  omega

theorem reluMaskReady_memory (s : MachineState) (ea ef a : ℕ) (ha : a ∉ reluMaskScratch) :
    (reluMaskReadyState s ea ef).memory a =
      storeWordsMemory (storeWordsMemory s.memory (s.memory 12) [1,s.memory (s.memory 4),0])
        (s.memory 7) (List.replicate (s.memory 6) (s.memory 8)) a := by
  simp only [reluMaskScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
  rcases ha with ⟨h4,h5,h6,h7,h8,h9,h10,h11,h12,h14,h16,h17,h18,h19,h21⟩
  simp only [reluMaskReadyState,reluMaskAndSetupResult,MachineState.write,h4,h5,h6,h7,↓reduceIte]
  rw [reluMaskFilled_memory _ _ _ _ (by simp [h4,h5,h6,h7])]
  apply storeWordsMemory_congr_at
  rw [reluMaskAppend_memory _ _ _ (by simp [h8,h9,h10,h11,h12,h14])]
  apply storeWordsMemory_congr_at
  exact reluMaskSetup_memory s a (by simp [h9,h10,h11,h14,h16,h17,h18,h19,h21])

theorem reluMaskReady_streams (s : MachineState) (ea ef : ℕ) :
    let r := reluMaskReadyState s ea ef
    r.input=s.input ∧ r.answer=s.answer ∧ r.outputRev=s.outputRev ∧
    r.queryRev=s.queryRev ∧ r.queriesRev=s.queriesRev := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem reluMaskReady_outside (s : MachineState) (ea ef a : ℕ) (ha : a ∉ reluMaskScratch)
    (hT : a<s.memory 7 ∨ s.memory 7+s.memory 6≤a)
    (hG : a<s.memory 12 ∨ s.memory 12+3≤a) :
    (reluMaskReadyState s ea ef).memory a=s.memory a := by
  rw [reluMaskReady_memory _ _ _ _ ha,storeWordsMemory_outside _ _ _ _ (by simpa using hT),
    storeWordsMemory_outside _ _ _ _ (by simpa using hG)]

theorem reluMaskReady_mask (s : MachineState) (ea ef : ℕ) (hT : 32≤s.memory 7)
    (i : Fin (s.memory 6)) :
    (reluMaskReadyState s ea ef).memory (s.memory 7+i.val)=s.memory 8 := by
  rw [reluMaskReady_memory _ _ _ _ (not_mem_reluMaskScratch _ (by omega))]
  simpa using storeWordsMemory_get
    (storeWordsMemory s.memory (s.memory 12) [1,s.memory (s.memory 4),0]) (s.memory 7)
    (List.replicate (s.memory 6) (s.memory 8)) ⟨i.val,by simp⟩

theorem reluMaskReady_signRecord (s : MachineState) (ea ef : ℕ) (hG : 32≤s.memory 12)
    (hTG : s.memory 7+s.memory 6≤s.memory 12) (i : Fin 3) :
    (reluMaskReadyState s ea ef).memory (s.memory 12+i.val)=([1,s.memory (s.memory 4),0] : List ℕ)[i.val] := by
  rw [reluMaskReady_memory _ _ _ _ (not_mem_reluMaskScratch _ (by omega)),
    storeWordsMemory_outside _ _ _ _ (Or.inr (by simpa using (show s.memory 7+s.memory 6≤s.memory 12+i.val by omega)))]
  exact storeWordsMemory_get s.memory (s.memory 12) [1,s.memory (s.memory 4),0] i

theorem not_mem_andScratch_of_not_mem_reluMaskScratch (a : ℕ) (ha : a ∉ reluMaskScratch) :
    a ∉ andScratch := by
  simp only [reluMaskScratch,andScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at ha ⊢
  tauto

end Autoformalization.ReLUQuadrature
