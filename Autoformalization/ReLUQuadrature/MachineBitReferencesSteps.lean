module

public import Autoformalization.ReLUQuadrature.BitReferenceWords
public import Autoformalization.ReLUQuadrature.MachineLoops
public import Autoformalization.ReLUQuadrature.EncodingSize
import Mathlib.Data.Nat.Bitwise

/-! Literal right-to-left bit-reference generation; coefficient magnitudes retain their actual word costs. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def bitReferencesPrefix : Program :=
  [.literal 7 1,.branchZero 4 10,.sub 5 5 7,.bitAnd 9 6 7,.bitXor 9 9 24,
   .add 9 9 17,.store 5 9,.shiftRight 6 6,.sub 4 4 7,.jump 1]

theorem bitReferencesPrefix_length : bitReferencesPrefix.length=10 := rfl

def bitReference (a n : ℕ) (negate : Bool) : ℕ :=
  n+(Bool.xor (a.testBit 0) negate).toNat

def bitReferencesState (frame : MachineState) (pc count pointer value scratch n : ℕ)
    (negate : Bool) (elapsed : ℕ) : MachineState :=
  {frame with
    pc:=pc
    memory:=fun i => if i=4 then count else if i=5 then pointer else if i=6 then value
      else if i=7 then 1 else if i=9 then scratch else if i=17 then n
      else if i=24 then negate.toNat else frame.memory i
    elapsed:=elapsed
    halted:=false }

theorem machineSteps_bitReferences_zero (tail : Program) (o : Oracle) (frame : MachineState)
    (pointer value scratch n elapsed : ℕ) (negate : Bool) :
    machineSteps (bitReferencesPrefix++tail) o 1 (bitReferencesState frame 1 0 pointer value scratch n negate elapsed)=
      some (bitReferencesState frame 10 0 pointer value scratch n negate (elapsed+13)) := by
  simp [machineSteps,machineStep,bitReferencesPrefix,bitReferencesState,instructionCost,
    Instruction.immediates,wordLength]

theorem machineSteps_bitReferences_extract (tail : Program) (o : Oracle) (frame : MachineState)
    (count pointer value scratch n elapsed : ℕ) (negate : Bool) :
    machineSteps (bitReferencesPrefix++tail) o 3
      (bitReferencesState frame 1 (count+1) (pointer+1) value scratch n negate elapsed)=
      some (bitReferencesState frame 4 (count+1) pointer value (value%2) n negate
        (elapsed+46+wordLength (count+1)+wordLength (pointer+1)+wordLength value)) := by
  simp [machineSteps,machineStep,bitReferencesPrefix,bitReferencesState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength,
    Nat.land_eq,Nat.and_comm value 1,Nat.one_and_eq_mod_two]
  constructor
  · funext i
    by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
      by_cases h7 : i=7 <;> by_cases h9 : i=9 <;> by_cases h17 : i=17 <;>
      by_cases h24 : i=24 <;> simp_all
  · omega

theorem machineSteps_bitReferences_reference (tail : Program) (o : Oracle) (frame : MachineState)
    (count pointer value n elapsed : ℕ) (negate : Bool) :
    machineSteps (bitReferencesPrefix++tail) o 2
      (bitReferencesState frame 4 count pointer value (value%2) n negate elapsed)=
      some (bitReferencesState frame 6 count pointer value (bitReference value n negate) n negate
        (elapsed+45+wordLength n)) := by
  rcases Nat.mod_two_eq_zero_or_one value with hv | hv <;> cases negate <;>
    simp [machineSteps,machineStep,bitReferencesPrefix,bitReferencesState,bitReference,
      MachineState.write,instructionCost,Instruction.immediates,wordLength,Nat.testBit_zero,hv]
  all_goals constructor
  all_goals try omega
  all_goals
    funext i
    by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
      by_cases h7 : i=7 <;> by_cases h9 : i=9 <;> by_cases h17 : i=17 <;>
      by_cases h24 : i=24 <;> simp_all [Nat.add_comm]

theorem machineSteps_bitReferences_store (tail : Program) (o : Oracle) (frame : MachineState)
    (count pointer value ref n elapsed : ℕ) (negate : Bool) (hp : 32 ≤ pointer) :
    machineSteps (bitReferencesPrefix++tail) o 1
      (bitReferencesState frame 6 count pointer value ref n negate elapsed)=
      some (bitReferencesState (frame.write pointer ref) 7 count pointer value ref n negate
        (elapsed+14+wordLength pointer+wordLength ref)) := by
  simp [machineSteps,machineStep,bitReferencesPrefix,bitReferencesState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext i
    by_cases hptr : i=pointer
    · subst i
      simp [show pointer≠4 by omega,show pointer≠5 by omega,show pointer≠6 by omega,
        show pointer≠7 by omega,show pointer≠9 by omega,show pointer≠17 by omega,
        show pointer≠24 by omega]
    · by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
        by_cases h7 : i=7 <;> by_cases h9 : i=9 <;> by_cases h17 : i=17 <;>
        by_cases h24 : i=24 <;> simp_all
  · omega

theorem machineSteps_bitReferences_advance (tail : Program) (o : Oracle) (frame : MachineState)
    (count pointer value ref n elapsed : ℕ) (negate : Bool) :
    machineSteps (bitReferencesPrefix++tail) o 3
      (bitReferencesState frame 7 (count+1) pointer value ref n negate elapsed)=
      some (bitReferencesState frame 1 count pointer (value/2) ref n negate
        (elapsed+46+wordLength value+wordLength (count+1))) := by
  simp [machineSteps,machineStep,bitReferencesPrefix,bitReferencesState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext i
    by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
      by_cases h7 : i=7 <;> by_cases h9 : i=9 <;> by_cases h17 : i=17 <;>
      by_cases h24 : i=24 <;> simp_all
  · omega

end Autoformalization.ReLUQuadrature
