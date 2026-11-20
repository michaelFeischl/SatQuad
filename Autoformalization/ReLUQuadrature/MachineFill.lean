module

public import Autoformalization.ReLUQuadrature.MachineMemory
public import Autoformalization.ReLUQuadrature.MachineLoops

/-! A fixed finite RAM fill loop, with actual writes, frames and bit-operation costs. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Remaining4, pointer5, value6; instruction0 initializes one7. -/
def fillPrefix : Program :=
  [.literal 7 1, .branchZero 4 6, .store 5 6, .add 5 5 7, .sub 4 4 7, .jump 1]

def fillState (frame : MachineState) (pc remaining pointer value elapsed : ℕ) : MachineState :=
  { frame with
    pc := pc
    memory := fun a => if a=4 then remaining else if a=5 then pointer else
      if a=6 then value else if a=7 then 1 else frame.memory a
    elapsed := elapsed
    halted := false }

/-- An explicit caller-state convention, not an executed input loader. -/
def fillEntry (frame : MachineState) (count base value : ℕ) : MachineState :=
  { frame with
    pc := 0
    memory := fun a => if a=4 then count else if a=5 then base else if a=6 then value else frame.memory a
    halted := false }

/-- Already prepared control cells require no mathematical state substitution. -/
theorem fillEntry_eq_self (frame : MachineState) (hpc : frame.pc=0) (hh : frame.halted=false) :
    fillEntry frame (frame.memory 4) (frame.memory 5) (frame.memory 6)=frame := by
  rcases frame with ⟨pc,mem,input,answer,output,query,history,time,halted⟩
  change pc=0 at hpc
  change halted=false at hh
  subst pc
  subst halted
  simp only [fillEntry,MachineState.mk.injEq,true_and,and_true]
  funext a
  by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;> simp_all

theorem machineSteps_fill_init (tail : Program) (oracle : Oracle) (frame : MachineState)
    (count base value : ℕ) :
    machineSteps (fillPrefix++tail) oracle 1 (fillEntry frame count base value)=
      some (fillState frame 1 count base value (frame.elapsed+8)) := by
  simp [machineSteps,machineStep,fillPrefix,fillEntry,fillState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  funext a
  by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
    by_cases h7 : a=7 <;> simp_all

/-- A successful loop test followed by the actual indirect RAM write. -/
theorem machineSteps_fill_store (tail : Program) (oracle : Oracle) (frame : MachineState)
    (remaining pointer value elapsed : ℕ) (hp : 32 ≤ pointer) :
    machineSteps (fillPrefix++tail) oracle 2 (fillState frame 1 (remaining+1) pointer value elapsed)=
      some (fillState (frame.write pointer value) 3 (remaining+1) pointer value
        (elapsed+22+wordLength (remaining+1)+wordLength pointer+wordLength value)) := by
  simp [machineSteps,machineStep,fillPrefix,fillState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext a
    by_cases hptr : a=pointer
    · subst a
      simp [show pointer ≠ 4 by omega,show pointer ≠ 5 by omega,
        show pointer ≠ 6 by omega,show pointer ≠ 7 by omega]
    · by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
        by_cases h7 : a=7 <;> simp_all
  · omega

/-- The pointer increment, remaining decrement and real loop jump. -/
theorem machineSteps_fill_advance (tail : Program) (oracle : Oracle) (frame : MachineState)
    (remaining pointer value elapsed : ℕ) :
    machineSteps (fillPrefix++tail) oracle 3 (fillState frame 3 (remaining+1) pointer value elapsed)=
      some (fillState frame 1 remaining (pointer+1) value
        (elapsed+44+wordLength (remaining+1)+wordLength pointer)) := by
  simp [machineSteps,machineStep,fillPrefix,fillState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext a
    by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
      by_cases h7 : a=7 <;> simp_all
  · omega

theorem machineSteps_fill_one (tail : Program) (oracle : Oracle) (frame : MachineState)
    (remaining pointer value elapsed : ℕ) (hp : 32 ≤ pointer) :
    machineSteps (fillPrefix++tail) oracle 5 (fillState frame 1 (remaining+1) pointer value elapsed)=
      some (fillState (frame.write pointer value) 1 remaining (pointer+1) value
        (elapsed+66+2*wordLength (remaining+1)+2*wordLength pointer+wordLength value)) := by
  rw [show 5=2+3 from rfl,machineSteps_add,machineSteps_fill_store _ _ _ _ _ _ _ hp,
    Option.bind_some,machineSteps_fill_advance]
  congr 2
  omega

theorem machineSteps_fill_zero (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer value elapsed : ℕ) :
    machineSteps (fillPrefix++tail) oracle 1 (fillState frame 1 0 pointer value elapsed)=
      some (fillState frame 6 0 pointer value (elapsed+12)) := by
  simp [machineSteps,machineStep,fillPrefix,fillState,instructionCost,Instruction.immediates,wordLength]

def fillStoredFrame (frame : MachineState) (count base value : ℕ) : MachineState :=
  {frame with memory := storeWordsMemory frame.memory base (List.replicate count value)}

/-- A literal countdown loop produces every repeated RAM word. -/
theorem machineSteps_fill_loop (tail : Program) (oracle : Oracle) (frame : MachineState)
    (count base value elapsed N : ℕ) (hp : 32 ≤ base) (hcap : base+count ≤ N) (hv : value ≤ N) :
    ∃ finalElapsed,
      machineSteps (fillPrefix++tail) oracle (5*count+1) (fillState frame 1 count base value elapsed)=
        some (fillState (fillStoredFrame frame count base value) 6 0 (base+count) value finalElapsed) ∧
      finalElapsed ≤ elapsed+(66+5*wordLength N)*count+12 := by
  induction count generalizing frame base elapsed with
  | zero =>
    refine ⟨elapsed+12,?_,by simp⟩
    simpa [fillStoredFrame,storeWordsMemory] using machineSteps_fill_zero tail oracle frame base value elapsed
  | succ count ih =>
    let nextElapsed := elapsed+66+2*wordLength (count+1)+2*wordLength base+wordLength value
    obtain ⟨e,he,hcost⟩ := ih (frame.write base value) (base+1) nextElapsed (by omega) (by omega)
    refine ⟨e,?_,?_⟩
    · rw [show 5*(count+1)+1=5+(5*count+1) by omega,machineSteps_add,
        machineSteps_fill_one _ _ _ _ _ _ _ hp,Option.bind_some]
      convert he using 1
      simp [fillStoredFrame,storeWordsMemory,MachineState.write,List.replicate_succ,
        Nat.add_comm,Nat.add_left_comm]
    · have hc := wordLength_mono (show count+1 ≤ N by omega)
      have hb := wordLength_mono (show base ≤ N by omega)
      have hvw := wordLength_mono hv
      dsimp only [nextElapsed] at hcost
      nlinarith only [hcost,hc,hb,hvw]

/-- Initialize one and execute the entire prefix, leaving an arbitrary continuation untouched. -/
theorem machineSteps_fill (tail : Program) (oracle : Oracle) (frame : MachineState)
    (count base value N : ℕ) (hp : 32 ≤ base) (hcap : base+count ≤ N) (hv : value ≤ N) :
    ∃ elapsed,
      machineSteps (fillPrefix++tail) oracle (5*count+2) (fillEntry frame count base value)=
        some (fillState (fillStoredFrame frame count base value) 6 0 (base+count) value elapsed) ∧
      elapsed ≤ frame.elapsed+100*(count+1)*wordLength N := by
  obtain ⟨e,he,hcost⟩ := machineSteps_fill_loop tail oracle frame count base value (frame.elapsed+8) N hp hcap hv
  refine ⟨e,?_,?_⟩
  · rw [show 5*count+2=1+(5*count+1) by omega,machineSteps_add,machineSteps_fill_init,Option.bind_some,he]
  · have hw : 0 < wordLength N := by unfold wordLength; omega
    nlinarith only [hcost,hw]

theorem fillState_frame (frame : MachineState) (pc count pointer value elapsed : ℕ) :
    let r := fillState frame pc count pointer value elapsed
    r.pc=pc ∧ r.halted=false ∧ r.memory 4=count ∧ r.memory 5=pointer ∧ r.memory 6=value ∧
    r.memory 7=1 ∧ r.input=frame.input ∧ r.answer=frame.answer ∧ r.outputRev=frame.outputRev ∧
    r.queryRev=frame.queryRev ∧ r.queriesRev=frame.queriesRev ∧ r.elapsed=elapsed ∧
    (∀ a, a<4 ∨ 7<a → r.memory a=frame.memory a) := by
  simp [fillState]
  intro a ha
  simp [show a ≠ 4 by omega,show a ≠ 5 by omega,show a ≠ 6 by omega,show a ≠ 7 by omega]

/-- Every written cell and all unrelated memory and streams are exposed. -/
theorem machineSteps_fill_spec (tail : Program) (oracle : Oracle) (frame : MachineState)
    (count base value N : ℕ) (hp : 32 ≤ base) (hcap : base+count ≤ N) (hv : value ≤ N) :
    ∃ result,
      machineSteps (fillPrefix++tail) oracle (5*count+2) (fillEntry frame count base value)=some result ∧
      result.pc=6 ∧ result.halted=false ∧ result.memory 4=0 ∧ result.memory 5=base+count ∧
      result.memory 6=value ∧ result.memory 7=1 ∧ result.input=frame.input ∧ result.answer=frame.answer ∧
      result.outputRev=frame.outputRev ∧ result.queryRev=frame.queryRev ∧ result.queriesRev=frame.queriesRev ∧
      (∀ i : Fin count, result.memory (base+i.val)=value) ∧
      (∀ a, a<4 ∨ 7<a →
        result.memory a=storeWordsMemory frame.memory base (List.replicate count value) a) ∧
      (∀ a, (a<4 ∨ 7<a) → (a<base ∨ base+count≤a) → result.memory a=frame.memory a) ∧
      result.elapsed ≤ frame.elapsed+100*(count+1)*wordLength N := by
  obtain ⟨e,hrun,hcost⟩ := machineSteps_fill tail oracle frame count base value N hp hcap hv
  let stored := fillStoredFrame frame count base value
  let result := fillState stored 6 0 (base+count) value e
  obtain ⟨hpc,hh,h4,h5,h6,h7,hi,ha,ho,hq,hist,ht,hm⟩ :=
    fillState_frame stored 6 0 (base+count) value e
  refine ⟨result,hrun,hpc,hh,h4,h5,h6,h7,hi,ha,ho,hq,hist,?_,hm,?_,hcost⟩
  · intro i
    rw [hm _ (Or.inr (by omega))]
    change storeWordsMemory frame.memory base (List.replicate count value) (base+i.val)=value
    have hi : i.val < (List.replicate count value).length := by simp
    simpa using storeWordsMemory_get frame.memory base (List.replicate count value) ⟨i.val,hi⟩
  · intro a hreg hout
    rw [hm a hreg]
    exact storeWordsMemory_outside frame.memory base (List.replicate count value) a (by simpa using hout)

end Autoformalization.ReLUQuadrature
