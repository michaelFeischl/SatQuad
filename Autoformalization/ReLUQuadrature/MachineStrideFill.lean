module

public import Autoformalization.ReLUQuadrature.MachineFill
public import Autoformalization.ReLUQuadrature.StrideWords

/-! An actual RAM loop builds arithmetic-progression metadata from the stride in register20. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def strideFillPrefix : Program :=
  [.literal 7 1,.branchZero 4 7,.store 5 6,.add 5 5 7,.add 6 6 20,.sub 4 4 7,.jump 1]

theorem strideFillPrefix_length : strideFillPrefix.length=7 := rfl

theorem machineSteps_strideFill_init (tail : Program) (o : Oracle) (s : MachineState)
    (count base value : ℕ) :
    machineSteps (strideFillPrefix++tail) o 1 (fillEntry s count base value)=
      some (fillState s 1 count base value (s.elapsed+8)) := by
  simp [machineSteps,machineStep,strideFillPrefix,fillEntry,fillState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  funext a
  by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;> by_cases h7 : a=7 <;> simp_all

theorem machineSteps_strideFill_store (tail : Program) (o : Oracle) (s : MachineState)
    (remaining pointer value elapsed : ℕ) (hp : 32≤pointer) :
    machineSteps (strideFillPrefix++tail) o 2 (fillState s 1 (remaining+1) pointer value elapsed)=
      some (fillState (s.write pointer value) 3 (remaining+1) pointer value
        (elapsed+22+wordLength (remaining+1)+wordLength pointer+wordLength value)) := by
  simp [machineSteps,machineStep,strideFillPrefix,fillState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext a
    by_cases hptr : a=pointer
    · subst a
      simp [show pointer≠4 by omega,show pointer≠5 by omega,show pointer≠6 by omega,show pointer≠7 by omega]
    · by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;> by_cases h7 : a=7 <;> simp_all
  · omega

theorem machineSteps_strideFill_advance (tail : Program) (o : Oracle) (s : MachineState)
    (remaining pointer value stride elapsed : ℕ) (hstride : s.memory 20=stride) :
    machineSteps (strideFillPrefix++tail) o 4 (fillState s 3 (remaining+1) pointer value elapsed)=
      some (fillState s 1 remaining (pointer+1) (value+stride)
        (elapsed+63+wordLength (remaining+1)+wordLength pointer+wordLength value+wordLength stride)) := by
  simp [machineSteps,machineStep,strideFillPrefix,fillState,MachineState.write,hstride,
    instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext a
    by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;> by_cases h7 : a=7 <;> simp_all
  · omega

theorem machineSteps_strideFill_one (tail : Program) (o : Oracle) (s : MachineState)
    (remaining pointer value stride elapsed : ℕ) (hp : 32≤pointer) (hstride : s.memory 20=stride) :
    machineSteps (strideFillPrefix++tail) o 6 (fillState s 1 (remaining+1) pointer value elapsed)=
      some (fillState (s.write pointer value) 1 remaining (pointer+1) (value+stride)
        (elapsed+85+2*wordLength (remaining+1)+2*wordLength pointer+2*wordLength value+wordLength stride)) := by
  rw [show 6=2+4 from rfl,machineSteps_add,machineSteps_strideFill_store _ _ _ _ _ _ _ hp,Option.bind_some]
  rw [machineSteps_strideFill_advance _ _ _ _ _ _ stride _
    (by simp [MachineState.write,hstride,show (20:ℕ)≠pointer by omega])]
  congr 2
  omega

theorem machineSteps_strideFill_zero (tail : Program) (o : Oracle) (s : MachineState)
    (pointer value elapsed : ℕ) :
    machineSteps (strideFillPrefix++tail) o 1 (fillState s 1 0 pointer value elapsed)=
      some (fillState s 7 0 pointer value (elapsed+12)) := by
  simp [machineSteps,machineStep,strideFillPrefix,fillState,instructionCost,Instruction.immediates,wordLength]

def strideFillStoredFrame (s : MachineState) (count base value stride : ℕ) : MachineState :=
  {s with memory:=storeWordsMemory s.memory base (strideWords count value stride)}

theorem machineSteps_strideFill_loop (tail : Program) (o : Oracle) (s : MachineState)
    (count base value stride elapsed cap : ℕ) (hp : 32≤base) (hstride : s.memory 20=stride)
    (hend : base+count≤cap) (hv : value+stride*count≤cap) :
    ∃ e, machineSteps (strideFillPrefix++tail) o (6*count+1) (fillState s 1 count base value elapsed)=
      some (fillState (strideFillStoredFrame s count base value stride) 7 0
        (base+count) (value+stride*count) e) ∧
      e≤elapsed+(85+7*wordLength cap)*count+12 := by
  induction count generalizing s base value elapsed with
  | zero =>
    refine ⟨elapsed+12,?_,by simp⟩
    simpa [strideFillStoredFrame,strideWords,storeWordsMemory] using
      machineSteps_strideFill_zero tail o s base value elapsed
  | succ count ih =>
    let nextElapsed := elapsed+85+2*wordLength (count+1)+2*wordLength base+2*wordLength value+wordLength stride
    obtain ⟨e,he,hcost⟩ := ih (s.write base value) (base+1) (value+stride) nextElapsed (by omega)
      (by simp [MachineState.write,hstride,show (20:ℕ)≠base by omega]) (by omega)
      (by simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hv)
    refine ⟨e,?_,?_⟩
    · rw [show 6*(count+1)+1=6+(6*count+1) by omega,machineSteps_add,
        machineSteps_strideFill_one _ _ _ _ _ _ _ _ hp hstride,Option.bind_some]
      convert he using 1;
        simp [strideFillStoredFrame,strideWords,storeWordsMemory,MachineState.write,Nat.mul_add,
          Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · have hc := wordLength_mono (show count+1≤cap by omega)
      have hb := wordLength_mono (show base≤cap by omega)
      have hvw := wordLength_mono (show value≤cap by omega)
      have hs := wordLength_mono (show stride≤cap by nlinarith only [hv])
      dsimp only [nextElapsed] at hcost
      nlinarith only [hcost,hc,hb,hvw,hs]

/-- The caller supplies actual pointer/value/stride registers, and every metadata cell is physically stored. -/
theorem machineSteps_strideFill (tail : Program) (o : Oracle) (s : MachineState)
    (count base value stride cap : ℕ) (hpc : s.pc=0) (hh : s.halted=false)
    (h4 : s.memory 4=count) (h5 : s.memory 5=base) (h6 : s.memory 6=value)
    (h20 : s.memory 20=stride) (hp : 32≤base) (hend : base+count≤cap) (hv : value+stride*count≤cap) :
    ∃ result,
      machineSteps (strideFillPrefix++tail) o (6*count+2) s=some result ∧
      result.pc=7 ∧ result.halted=false ∧ result.memory 4=0 ∧ result.memory 5=base+count ∧
      result.memory 6=value+stride*count ∧ result.memory 7=1 ∧ result.memory 20=stride ∧
      (∀ i : Fin count, result.memory (base+i.val)=value+stride*i.val) ∧
      (∀ a, (a<4 ∨ 7<a) → (a<base ∨ base+count≤a) → result.memory a=s.memory a) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed≤s.elapsed+150*(count+1)*wordLength cap := by
  obtain ⟨e,hr,hcost⟩ := machineSteps_strideFill_loop tail o s count base value stride (s.elapsed+8) cap hp h20 hend hv
  have hentry : fillEntry s count base value=s := by
    rw [←h4,←h5,←h6]
    exact fillEntry_eq_self s hpc hh
  have hi := machineSteps_strideFill_init tail o s count base value
  rw [hentry] at hi
  let stored := strideFillStoredFrame s count base value stride
  obtain ⟨hpc',hh',h4',h5',h6',h7',hinput,hanswer,hout,hquery,hist,ht,hm⟩ :=
    fillState_frame stored 7 0 (base+count) (value+stride*count) e
  have hframe : ∀ a, (a<4 ∨ 7<a) → (a<base ∨ base+count≤a) →
      (fillState stored 7 0 (base+count) (value+stride*count) e).memory a=s.memory a := by
    intro a ha hb
    rw [hm a ha]
    exact storeWordsMemory_outside s.memory base (strideWords count value stride) a
      (by simpa only [strideWords_length] using hb)
  refine ⟨_,?_,hpc',hh',h4',h5',h6',h7',?_,?_,hframe,hinput,hanswer,hout,hquery,hist,?_⟩
  · rw [show 6*count+2=1+(6*count+1) by omega,machineSteps_add,hi,Option.bind_some]
    exact hr
  · exact (hframe 20 (Or.inr (by omega)) (Or.inl (by omega))).trans h20
  · intro i
    rw [hm _ (Or.inr (by omega))]
    change storeWordsMemory s.memory base (strideWords count value stride) (base+i.val)=_
    simpa only [strideWords_get] using storeWordsMemory_get s.memory base (strideWords count value stride)
      ⟨i.val,by rw [strideWords_length]; exact i.isLt⟩
  · have hw : 0<wordLength cap := by unfold wordLength; omega
    change e≤_
    nlinarith only [hcost,hw]

end Autoformalization.ReLUQuadrature
