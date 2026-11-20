module

public import Autoformalization.ReLUQuadrature.MachineMemory
public import Autoformalization.ReLUQuadrature.MachineLoops

/-! Actual carry propagation through a little-endian RAM array, using only bit cells. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Pointer5, loaded bit6, one7, zero8; the two literals execute before any heap access. -/
def incrementBitsPrefix : Program :=
  [.literal 7 1,.literal 8 0,.load 6 5,.branchZero 6 7,.store 5 8,.add 5 5 7,.jump 2,.store 5 7]

def incrementBitsState (frame : MachineState) (pc pointer bit elapsed : ℕ) : MachineState :=
  { frame with
    pc := pc
    memory := fun a => if a=5 then pointer else if a=6 then bit else
      if a=7 then 1 else if a=8 then 0 else frame.memory a
    elapsed := elapsed
    halted := false }

/-- Explicit prepared-pointer convention; integration must reach this actual state. -/
def incrementBitsEntry (frame : MachineState) (base : ℕ) : MachineState :=
  {frame.write 5 base with pc:=0,halted:=false}

theorem incrementBitsEntry_eq_self (frame : MachineState) (hpc : frame.pc=0) (hh : frame.halted=false) :
    incrementBitsEntry frame (frame.memory 5)=frame := by
  rcases frame with ⟨pc,mem,input,answer,output,query,history,time,halted⟩
  change pc=0 at hpc
  change halted=false at hh
  subst pc
  subst halted
  simp only [incrementBitsEntry,MachineState.write,MachineState.mk.injEq,true_and,and_true]
  funext a
  by_cases ha : a=5 <;> simp_all

theorem machineSteps_incrementBits_init (tail : Program) (oracle : Oracle) (frame : MachineState)
    (base : ℕ) :
    machineSteps (incrementBitsPrefix++tail) oracle 2 (incrementBitsEntry frame base)=
      some (incrementBitsState frame 2 base (frame.memory 6) (frame.elapsed+18)) := by
  simp [machineSteps,machineStep,incrementBitsPrefix,incrementBitsEntry,incrementBitsState,
    MachineState.write,instructionCost,Instruction.immediates,wordLength]
  funext a
  by_cases h5 : a=5 <;> by_cases h6 : a=6 <;> by_cases h7 : a=7 <;> by_cases h8 : a=8 <;> simp_all

/-- Load a real one bit, take the nonzero branch and clear precisely that heap cell. -/
theorem machineSteps_incrementBits_clear (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer oldBit elapsed : ℕ) (hp : 32≤pointer) (hone : frame.memory pointer=1) :
    machineSteps (incrementBitsPrefix++tail) oracle 3 (incrementBitsState frame 2 pointer oldBit elapsed)=
      some (incrementBitsState (frame.write pointer 0) 5 pointer 1
        (elapsed+41+2*wordLength pointer)) := by
  have h5 : pointer ≠ 5 := by omega
  have h6 : pointer ≠ 6 := by omega
  have h7 : pointer ≠ 7 := by omega
  have h8 : pointer ≠ 8 := by omega
  simp [machineSteps,machineStep,incrementBitsPrefix,incrementBitsState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength,h5,h6,h7,h8,hone]
  constructor
  · funext a
    by_cases hptr : a=pointer
    · subst a
      simp [h5,h6,h7,h8]
    · by_cases ha5 : a=5 <;> by_cases ha6 : a=6 <;> by_cases ha7 : a=7 <;>
        by_cases ha8 : a=8 <;> simp_all
  · omega

theorem machineSteps_incrementBits_advance (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer elapsed : ℕ) :
    machineSteps (incrementBitsPrefix++tail) oracle 2 (incrementBitsState frame 5 pointer 1 elapsed)=
      some (incrementBitsState frame 2 (pointer+1) 1 (elapsed+28+wordLength pointer)) := by
  simp [machineSteps,machineStep,incrementBitsPrefix,incrementBitsState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext a
    by_cases ha5 : a=5 <;> by_cases ha6 : a=6 <;> by_cases ha7 : a=7 <;>
      by_cases ha8 : a=8 <;> simp_all
  · omega

theorem machineSteps_incrementBits_one (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer oldBit elapsed : ℕ) (hp : 32≤pointer) (hone : frame.memory pointer=1) :
    machineSteps (incrementBitsPrefix++tail) oracle 5 (incrementBitsState frame 2 pointer oldBit elapsed)=
      some (incrementBitsState (frame.write pointer 0) 2 (pointer+1) 1
        (elapsed+69+3*wordLength pointer)) := by
  rw [show 5=3+2 from rfl,machineSteps_add,machineSteps_incrementBits_clear _ _ _ _ _ _ hp hone,
    Option.bind_some,machineSteps_incrementBits_advance]
  congr 2
  omega

/-- Load the actual first zero, branch to the last store and set that bit to one. -/
theorem machineSteps_incrementBits_stop (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer oldBit elapsed : ℕ) (hp : 32≤pointer) (hzero : frame.memory pointer=0) :
    machineSteps (incrementBitsPrefix++tail) oracle 3 (incrementBitsState frame 2 pointer oldBit elapsed)=
      some (incrementBitsState (frame.write pointer 1) 8 pointer 0
        (elapsed+41+2*wordLength pointer)) := by
  have h5 : pointer ≠ 5 := by omega
  have h6 : pointer ≠ 6 := by omega
  have h7 : pointer ≠ 7 := by omega
  have h8 : pointer ≠ 8 := by omega
  simp [machineSteps,machineStep,incrementBitsPrefix,incrementBitsState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength,h5,h6,h7,h8,hzero]
  constructor
  · funext a
    by_cases hptr : a=pointer
    · subst a
      simp [h5,h6,h7,h8]
    · by_cases ha5 : a=5 <;> by_cases ha6 : a=6 <;> by_cases ha7 : a=7 <;>
        by_cases ha8 : a=8 <;> simp_all
  · omega

def incrementBitsStoredFrame (frame : MachineState) (base carry : ℕ) : MachineState :=
  {frame with memory := storeWordsMemory frame.memory base (List.replicate carry 0++[1])}

/-- The actual carry loop clears exactly the preceding ones and sets the following zero. -/
theorem machineSteps_incrementBits_loop (tail : Program) (oracle : Oracle) (frame : MachineState)
    (carry base oldBit elapsed N : ℕ) (hp : 32≤base) (hcap : base+carry≤N)
    (hones : ∀ i, i<carry → frame.memory (base+i)=1) (hzero : frame.memory (base+carry)=0) :
    ∃ finalElapsed,
      machineSteps (incrementBitsPrefix++tail) oracle (5*carry+3)
        (incrementBitsState frame 2 base oldBit elapsed)=
        some (incrementBitsState (incrementBitsStoredFrame frame base carry) 8 (base+carry) 0 finalElapsed) ∧
      finalElapsed≤elapsed+(69+3*wordLength N)*carry+41+2*wordLength N := by
  induction carry generalizing frame base oldBit elapsed with
  | zero =>
    refine ⟨elapsed+41+2*wordLength base,?_,?_⟩
    · simpa [incrementBitsStoredFrame,storeWordsMemory,MachineState.write] using
        machineSteps_incrementBits_stop tail oracle frame base oldBit elapsed hp (by simpa using hzero)
    · have hw := wordLength_mono (show base≤N by omega)
      omega
  | succ carry ih =>
    have hfirst : frame.memory base=1 := by simpa using hones 0 (by omega)
    have hn : ∀ i, i<carry → (frame.write base 0).memory (base+1+i)=1 := by
      intro i hi
      simp only [MachineState.write,show base+1+i ≠ base by omega,ite_false]
      convert hones (i+1) (by omega) using 1
      congr 1
      omega
    have hz : (frame.write base 0).memory (base+1+carry)=0 := by
      simp only [MachineState.write,show base+1+carry ≠ base by omega,ite_false]
      convert hzero using 1
      congr 1
      omega
    let nextElapsed := elapsed+69+3*wordLength base
    obtain ⟨e,he,hcost⟩ := ih (frame.write base 0) (base+1) 1 nextElapsed (by omega) (by omega) hn hz
    refine ⟨e,?_,?_⟩
    · rw [show 5*(carry+1)+3=5+(5*carry+3) by omega,machineSteps_add,
        machineSteps_incrementBits_one _ _ _ _ _ _ hp hfirst,Option.bind_some]
      convert he using 1
      simp [incrementBitsStoredFrame,storeWordsMemory,MachineState.write,List.replicate_succ,
        Nat.add_comm,Nat.add_left_comm]
    · have hw := wordLength_mono (show base≤N by omega)
      dsimp only [nextElapsed] at hcost
      nlinarith only [hcost,hw]

/-- Full actual initialized carry propagation, with a bound on real pointer-word costs. -/
theorem machineSteps_incrementBits (tail : Program) (oracle : Oracle) (frame : MachineState)
    (carry base N : ℕ) (hp : 32≤base) (hcap : base+carry≤N)
    (hones : ∀ i, i<carry → frame.memory (base+i)=1) (hzero : frame.memory (base+carry)=0) :
    ∃ elapsed,
      machineSteps (incrementBitsPrefix++tail) oracle (5*carry+5) (incrementBitsEntry frame base)=
        some (incrementBitsState (incrementBitsStoredFrame frame base carry) 8 (base+carry) 0 elapsed) ∧
      elapsed≤frame.elapsed+200*(carry+1)*wordLength N := by
  obtain ⟨e,he,hcost⟩ := machineSteps_incrementBits_loop tail oracle frame carry base (frame.memory 6)
    (frame.elapsed+18) N hp hcap hones hzero
  refine ⟨e,?_,?_⟩
  · rw [show 5*carry+5=2+(5*carry+3) by omega,machineSteps_add,machineSteps_incrementBits_init,
      Option.bind_some,he]
  · have hw : 0<wordLength N := by unfold wordLength; omega
    nlinarith only [hcost,hw]

theorem incrementBitsState_frame (frame : MachineState) (pc pointer bit elapsed : ℕ) :
    let r := incrementBitsState frame pc pointer bit elapsed
    r.pc=pc ∧ r.halted=false ∧ r.memory 5=pointer ∧ r.memory 6=bit ∧ r.memory 7=1 ∧ r.memory 8=0 ∧
    r.input=frame.input ∧ r.answer=frame.answer ∧ r.outputRev=frame.outputRev ∧
    r.queryRev=frame.queryRev ∧ r.queriesRev=frame.queriesRev ∧ r.elapsed=elapsed ∧
    (∀ a, a<5 ∨ 8<a → r.memory a=frame.memory a) := by
  simp [incrementBitsState]
  intro a ha
  simp [show a ≠ 5 by omega,show a ≠ 6 by omega,show a ≠ 7 by omega,show a ≠ 8 by omega]

/-- Exact written RAM, original-memory frame and untouched streams after the real carry loop. -/
theorem machineSteps_incrementBits_spec (tail : Program) (oracle : Oracle) (frame : MachineState)
    (carry base N : ℕ) (hp : 32≤base) (hcap : base+carry≤N)
    (hones : ∀ i, i<carry → frame.memory (base+i)=1) (hzero : frame.memory (base+carry)=0) :
    ∃ result,
      machineSteps (incrementBitsPrefix++tail) oracle (5*carry+5) (incrementBitsEntry frame base)=some result ∧
      result.pc=8 ∧ result.halted=false ∧ result.memory 5=base+carry ∧ result.memory 6=0 ∧
      result.memory 7=1 ∧ result.memory 8=0 ∧ result.input=frame.input ∧ result.answer=frame.answer ∧
      result.outputRev=frame.outputRev ∧ result.queryRev=frame.queryRev ∧ result.queriesRev=frame.queriesRev ∧
      (∀ a, a<5 ∨ 8<a → result.memory a=
        storeWordsMemory frame.memory base (List.replicate carry 0++[1]) a) ∧
      (∀ a, (a<5 ∨ 8<a) → (a<base ∨ base+carry<a) → result.memory a=frame.memory a) ∧
      result.elapsed≤frame.elapsed+200*(carry+1)*wordLength N := by
  obtain ⟨e,hrun,hcost⟩ := machineSteps_incrementBits tail oracle frame carry base N hp hcap hones hzero
  let stored := incrementBitsStoredFrame frame base carry
  let result := incrementBitsState stored 8 (base+carry) 0 e
  obtain ⟨hpc,hh,h5,h6,h7,h8,hi,ha,ho,hq,hist,ht,hm⟩ :=
    incrementBitsState_frame stored 8 (base+carry) 0 e
  refine ⟨result,hrun,hpc,hh,h5,h6,h7,h8,hi,ha,ho,hq,hist,hm,?_,hcost⟩
  intro a hreg hout
  rw [hm a hreg]
  exact storeWordsMemory_outside frame.memory base (List.replicate carry 0++[1]) a (by simp; omega)

end Autoformalization.ReLUQuadrature
