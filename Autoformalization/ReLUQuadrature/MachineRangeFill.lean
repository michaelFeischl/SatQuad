module

public import Autoformalization.ReLUQuadrature.MachineFill

/-! A literal RAM loop writes consecutive natural references, including the empty range. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Remaining4, destination5, next value6; initialize one7 and increment both destination and value. -/
def rangeFillPrefix : Program :=
  [.literal 7 1,.branchZero 4 7,.store 5 6,.add 5 5 7,.add 6 6 7,.sub 4 4 7,.jump 1]

theorem rangeFillPrefix_length : rangeFillPrefix.length=7 := rfl

theorem machineSteps_rangeFill_init (tail : Program) (oracle : Oracle) (frame : MachineState)
    (count base value : ℕ) :
    machineSteps (rangeFillPrefix++tail) oracle 1 (fillEntry frame count base value)=
      some (fillState frame 1 count base value (frame.elapsed+8)) := by
  simp [machineSteps,machineStep,rangeFillPrefix,fillEntry,fillState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  funext a
  by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
    by_cases h7 : a=7 <;> simp_all

theorem machineSteps_rangeFill_store (tail : Program) (oracle : Oracle) (frame : MachineState)
    (remaining pointer value elapsed : ℕ) (hp : 32 ≤ pointer) :
    machineSteps (rangeFillPrefix++tail) oracle 2 (fillState frame 1 (remaining+1) pointer value elapsed)=
      some (fillState (frame.write pointer value) 3 (remaining+1) pointer value
        (elapsed+22+wordLength (remaining+1)+wordLength pointer+wordLength value)) := by
  simp [machineSteps,machineStep,rangeFillPrefix,fillState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext a
    by_cases hptr : a=pointer
    · subst a
      simp [show pointer≠4 by omega,show pointer≠5 by omega,
        show pointer≠6 by omega,show pointer≠7 by omega]
    · by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
        by_cases h7 : a=7 <;> simp_all
  · omega

theorem machineSteps_rangeFill_advance (tail : Program) (oracle : Oracle) (frame : MachineState)
    (remaining pointer value elapsed : ℕ) :
    machineSteps (rangeFillPrefix++tail) oracle 4 (fillState frame 3 (remaining+1) pointer value elapsed)=
      some (fillState frame 1 remaining (pointer+1) (value+1)
        (elapsed+62+wordLength (remaining+1)+wordLength pointer+wordLength value)) := by
  simp [machineSteps,machineStep,rangeFillPrefix,fillState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext a
    by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
      by_cases h7 : a=7 <;> simp_all
  · omega

theorem machineSteps_rangeFill_one (tail : Program) (oracle : Oracle) (frame : MachineState)
    (remaining pointer value elapsed : ℕ) (hp : 32 ≤ pointer) :
    machineSteps (rangeFillPrefix++tail) oracle 6 (fillState frame 1 (remaining+1) pointer value elapsed)=
      some (fillState (frame.write pointer value) 1 remaining (pointer+1) (value+1)
        (elapsed+84+2*wordLength (remaining+1)+2*wordLength pointer+2*wordLength value)) := by
  rw [show 6=2+4 from rfl,machineSteps_add,machineSteps_rangeFill_store _ _ _ _ _ _ _ hp,
    Option.bind_some,machineSteps_rangeFill_advance]
  congr 2
  omega

theorem machineSteps_rangeFill_zero (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer value elapsed : ℕ) :
    machineSteps (rangeFillPrefix++tail) oracle 1 (fillState frame 1 0 pointer value elapsed)=
      some (fillState frame 7 0 pointer value (elapsed+12)) := by
  simp [machineSteps,machineStep,rangeFillPrefix,fillState,instructionCost,Instruction.immediates,wordLength]

def rangeFillStoredFrame (frame : MachineState) (count base value : ℕ) : MachineState :=
  {frame with memory:=storeWordsMemory frame.memory base (List.range' value count)}

/-- Induction executes each actual store and both increments before consuming the next range cell. -/
theorem machineSteps_rangeFill_loop (tail : Program) (oracle : Oracle) (frame : MachineState)
    (count base value elapsed cap : ℕ) (hp : 32 ≤ base)
    (hcap : base+count ≤ cap) (hv : value+count ≤ cap) :
    ∃ finalElapsed,
      machineSteps (rangeFillPrefix++tail) oracle (6*count+1) (fillState frame 1 count base value elapsed)=
        some (fillState (rangeFillStoredFrame frame count base value) 7 0 (base+count) (value+count) finalElapsed) ∧
      finalElapsed ≤ elapsed+(84+6*wordLength cap)*count+12 := by
  induction count generalizing frame base value elapsed with
  | zero =>
    refine ⟨elapsed+12,?_,by simp⟩
    simpa [rangeFillStoredFrame,storeWordsMemory] using machineSteps_rangeFill_zero tail oracle frame base value elapsed
  | succ count ih =>
    let nextElapsed := elapsed+84+2*wordLength (count+1)+2*wordLength base+2*wordLength value
    obtain ⟨e,he,hcost⟩ := ih (frame.write base value) (base+1) (value+1) nextElapsed
      (by omega) (by omega) (by omega)
    refine ⟨e,?_,?_⟩
    · rw [show 6*(count+1)+1=6+(6*count+1) by omega,machineSteps_add,
        machineSteps_rangeFill_one _ _ _ _ _ _ _ hp,Option.bind_some]
      convert he using 1
      simp [rangeFillStoredFrame,storeWordsMemory,MachineState.write,List.range'_succ,
        Nat.add_comm,Nat.add_left_comm]
    · have hc := wordLength_mono (show count+1 ≤ cap by omega)
      have hb := wordLength_mono (show base ≤ cap by omega)
      have hvw := wordLength_mono (show value ≤ cap by omega)
      dsimp only [nextElapsed] at hcost
      nlinarith only [hcost,hc,hb,hvw]

/-- Caller registers are explicit actual state observations, not an implicit range initializer. -/
theorem machineSteps_rangeFill (tail : Program) (oracle : Oracle) (s : MachineState)
    (count base value cap : ℕ) (hpc : s.pc=0) (hh : s.halted=false)
    (h4 : s.memory 4=count) (h5 : s.memory 5=base) (h6 : s.memory 6=value)
    (hp : 32 ≤ base) (hcap : base+count ≤ cap) (hv : value+count ≤ cap) :
    ∃ result,
      machineSteps (rangeFillPrefix++tail) oracle (6*count+2) s=some result ∧
      result.pc=7 ∧ result.halted=false ∧ result.memory 4=0 ∧ result.memory 5=base+count ∧
      result.memory 6=value+count ∧ result.memory 7=1 ∧
      (∀ i : Fin count, result.memory (base+i.val)=value+i.val) ∧
      (∀ a, (a < 4 ∨ 7 < a) → (a < base ∨ base+count ≤ a) → result.memory a=s.memory a) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed ≤ s.elapsed+150*(count+1)*wordLength cap := by
  obtain ⟨e,hr,hcost⟩ := machineSteps_rangeFill_loop tail oracle s count base value (s.elapsed+8) cap hp hcap hv
  have hentry : fillEntry s count base value=s := by
    rw [←h4,←h5,←h6]
    exact fillEntry_eq_self s hpc hh
  have hrun : machineSteps (rangeFillPrefix++tail) oracle (6*count+2) s=
      some (fillState (rangeFillStoredFrame s count base value) 7 0 (base+count) (value+count) e) := by
    have hi := machineSteps_rangeFill_init tail oracle s count base value
    rw [hentry] at hi
    rw [show 6*count+2=1+(6*count+1) by omega,machineSteps_add,hi,Option.bind_some]
    exact hr
  let stored := rangeFillStoredFrame s count base value
  obtain ⟨hpc',hh',h4',h5',h6',h7',hi,ha,ho,hq,hist,ht,hm⟩ :=
    fillState_frame stored 7 0 (base+count) (value+count) e
  refine ⟨_,hrun,hpc',hh',h4',h5',h6',h7',?_,?_,hi,ha,ho,hq,hist,?_⟩
  · intro i
    rw [hm _ (Or.inr (by omega))]
    change storeWordsMemory s.memory base (List.range' value count) (base+i.val)=value+i.val
    simpa using storeWordsMemory_get s.memory base (List.range' value count) ⟨i.val,by simp⟩
  · intro a hreg hout
    rw [hm a hreg]
    exact storeWordsMemory_outside s.memory base (List.range' value count) a (by simpa using hout)
  · have hw : 0 < wordLength cap := by unfold wordLength; omega
    change e≤_
    nlinarith only [hcost,hw]

end Autoformalization.ReLUQuadrature
