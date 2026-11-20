module

public import Autoformalization.ReLUQuadrature.MachineMemory
public import Autoformalization.ReLUQuadrature.MachineLoops
public import Autoformalization.ReLUQuadrature.EncodingSize

/-! Actual forward RAM copying with explicit register and instruction costs. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def copyWordsPrefix : Program :=
  [.literal 7 1,.branchZero 4 8,.load 9 5,.store 6 9,.add 5 5 7,.add 6 6 7,.sub 4 4 7,.jump 1]

theorem copyWordsPrefix_length : copyWordsPrefix.length=8 := rfl

def copyWordsState (frame : MachineState) (pc count source target scratch elapsed : ℕ) : MachineState :=
  {frame with
    pc:=pc
    memory:=fun i => if i=4 then count else if i=5 then source else if i=6 then target
      else if i=7 then 1 else if i=9 then scratch else frame.memory i
    elapsed:=elapsed
    halted:=false }

theorem machineSteps_copyWords_zero (tail : Program) (o : Oracle) (frame : MachineState)
    (source target scratch elapsed : ℕ) :
    machineSteps (copyWordsPrefix++tail) o 1 (copyWordsState frame 1 0 source target scratch elapsed)=
      some (copyWordsState frame 8 0 source target scratch (elapsed+13)) := by
  simp [machineSteps,machineStep,copyWordsPrefix,copyWordsState,instructionCost,Instruction.immediates,wordLength]

theorem machineSteps_copyWords_read (tail : Program) (o : Oracle) (frame : MachineState)
    (count source target scratch elapsed : ℕ) (hs : 32 ≤ source) :
    machineSteps (copyWordsPrefix++tail) o 2 (copyWordsState frame 1 (count+1) source target scratch elapsed)=
      some (copyWordsState frame 3 (count+1) source target (frame.memory source)
        (elapsed+24+wordLength (count+1)+wordLength source+wordLength (frame.memory source))) := by
  simp [machineSteps,machineStep,copyWordsPrefix,copyWordsState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength,
    show source≠4 by omega,show source≠5 by omega,show source≠6 by omega,
    show source≠7 by omega,show source≠9 by omega]
  constructor
  · funext i
    by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
      by_cases h7 : i=7 <;> by_cases h9 : i=9 <;> simp_all
  · omega

theorem machineSteps_copyWords_write (tail : Program) (o : Oracle) (frame : MachineState)
    (count source target value elapsed : ℕ) (ht : 32 ≤ target) :
    machineSteps (copyWordsPrefix++tail) o 1 (copyWordsState frame 3 count source target value elapsed)=
      some (copyWordsState (frame.write target value) 4 count source target value
        (elapsed+13+wordLength target+wordLength value)) := by
  simp [machineSteps,machineStep,copyWordsPrefix,copyWordsState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext i
    by_cases hi : i=target
    · subst i
      simp [show target≠4 by omega,show target≠5 by omega,show target≠6 by omega,
        show target≠7 by omega,show target≠9 by omega]
    · by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
        by_cases h7 : i=7 <;> by_cases h9 : i=9 <;> simp_all
  · omega

theorem machineSteps_copyWords_advance (tail : Program) (o : Oracle) (frame : MachineState)
    (count source target value elapsed : ℕ) :
    machineSteps (copyWordsPrefix++tail) o 4 (copyWordsState frame 4 (count+1) source target value elapsed)=
      some (copyWordsState frame 1 count (source+1) (target+1) value
        (elapsed+64+wordLength source+wordLength target+wordLength (count+1))) := by
  simp [machineSteps,machineStep,copyWordsPrefix,copyWordsState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext i
    by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
      by_cases h7 : i=7 <;> by_cases h9 : i=9 <;> simp_all
  · omega

theorem machineSteps_copyWords_one (tail : Program) (o : Oracle) (frame : MachineState)
    (count source target scratch elapsed : ℕ) (hs : 32 ≤ source) (ht : 32 ≤ target) :
    machineSteps (copyWordsPrefix++tail) o 7 (copyWordsState frame 1 (count+1) source target scratch elapsed)=
      some (copyWordsState (frame.write target (frame.memory source)) 1 count (source+1) (target+1)
        (frame.memory source)
        (elapsed+101+2*wordLength (count+1)+2*wordLength source+2*wordLength target+
          2*wordLength (frame.memory source))) := by
  rw [show 7=2+(1+4) from rfl,machineSteps_add,machineSteps_copyWords_read _ _ _ _ _ _ _ _ hs,
    Option.bind_some,machineSteps_add,machineSteps_copyWords_write _ _ _ _ _ _ _ _ ht,
    Option.bind_some,machineSteps_copyWords_advance]
  congr 2
  omega

def copyWordsInitResult (s : MachineState) : MachineState :=
  {s.write 7 1 with pc:=1,elapsed:=s.elapsed+8}

theorem machineSteps_copyWords_init (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (copyWordsPrefix++tail) o 1 s=some (copyWordsInitResult s) := by
  simp [machineSteps,machineStep,copyWordsPrefix,copyWordsInitResult,hp,hh,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]

end Autoformalization.ReLUQuadrature
