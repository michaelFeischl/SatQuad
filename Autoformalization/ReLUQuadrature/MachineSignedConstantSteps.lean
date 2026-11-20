module

public import Autoformalization.ReLUQuadrature.MachineConstOne
public import Autoformalization.ReLUQuadrature.MachineBitReferences

/-! Literal staging of source shifted integer constants using two shared gates and exact bit references. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def signedConstantInit : Program := [.copy 4 20,.copy 5 23,.copy 21 8]
def signedConstantFillSetup : Program := [.copy 4 20,.copy 5 23,.copy 6 21]
def signedConstantBitSetup : Program := [.sub 4 20 22,.copy 5 23,.add 5 5 4,.sub 6 25 24,.copy 17 21]
def signedConstantBeforeFill : Program :=
  signedConstantInit++relocateProgram 3 constOneMachinePrefix++signedConstantFillSetup
def signedConstantBeforeBits : Program :=
  signedConstantBeforeFill++relocateProgram 39 fillPrefix++signedConstantBitSetup
def signedConstantPrefix : Program :=
  signedConstantBeforeBits++relocateProgram 50 bitReferencesPrefix

theorem signedConstantBeforeFill_length : signedConstantBeforeFill.length=39 := by decide
theorem signedConstantBeforeBits_length : signedConstantBeforeBits.length=50 := by decide
theorem signedConstantPrefix_length : signedConstantPrefix.length=60 := by decide

def signedConstantInitCost (s : MachineState) : ℕ :=
  40+wordLength (s.memory 20)+wordLength (s.memory 23)+wordLength (s.memory 8)
def signedConstantInitResult (s : MachineState) : MachineState :=
  { ((s.write 4 (s.memory 20)).write 5 (s.memory 23)).write 21 (s.memory 8) with
    pc:=3
    elapsed:=s.elapsed+signedConstantInitCost s }

theorem machineSteps_signedConstant_init (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (signedConstantInit++tail) o 3 s=some (signedConstantInitResult s) := by
  simp [machineSteps,machineStep,signedConstantInit,signedConstantInitCost,signedConstantInitResult,
    hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

def signedConstantFillCost (s : MachineState) : ℕ :=
  66+wordLength (s.memory 20)+wordLength (s.memory 23)+wordLength (s.memory 21)
def signedConstantFillResult (s : MachineState) : MachineState :=
  { ((s.write 4 (s.memory 20)).write 5 (s.memory 23)).write 6 (s.memory 21) with
    pc:=39
    elapsed:=s.elapsed+signedConstantFillCost s }

theorem machineSteps_signedConstant_fillSetup (pre tail : Program) (hlen : pre.length=36)
    (o : Oracle) (s : MachineState) (hp : s.pc=36) (hh : s.halted=false) :
    machineSteps (pre++signedConstantFillSetup++tail) o 3 s=some (signedConstantFillResult s) := by
  simp [machineSteps,machineStep,signedConstantFillSetup,signedConstantFillCost,signedConstantFillResult,
    hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength,List.getElem?_append,hlen]
  omega

def signedConstantBitCost (s : MachineState) : ℕ :=
  123+wordLength (s.memory 20)+wordLength (s.memory 22)+2*wordLength (s.memory 23)+
    wordLength (s.memory 20-s.memory 22)+wordLength (s.memory 25)+wordLength (s.memory 24)+wordLength (s.memory 21)
def signedConstantBitResult (s : MachineState) : MachineState :=
  { ((((s.write 4 (s.memory 20-s.memory 22)).write 5 (s.memory 23+(s.memory 20-s.memory 22))).write
      6 (s.memory 25-s.memory 24)).write 17 (s.memory 21)) with
    pc:=50
    elapsed:=s.elapsed+signedConstantBitCost s }

theorem machineSteps_signedConstant_bitSetup (pre tail : Program) (hlen : pre.length=45)
    (o : Oracle) (s : MachineState) (hp : s.pc=45) (hh : s.halted=false) :
    machineSteps (pre++signedConstantBitSetup++tail) o 5 s=some (signedConstantBitResult s) := by
  simp [machineSteps,machineStep,signedConstantBitSetup,signedConstantBitCost,signedConstantBitResult,
    hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength,List.getElem?_append,hlen]
  constructor
  · funext i
    by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;> by_cases h17 : i=17 <;> simp_all
  · omega

/-- Exact source digit references produced in the high portion of the padded constant. -/
theorem signedConstant_reference (B q : ℕ) (z : ℤ) (i : Fin (B-q)) :
    Bool.xor ((z.natAbs-(decide (z<0)).toNat).testBit (B-q-1-i.val)) (decide (z<0))=
      signedBits B (z*(2 : ℤ)^q) ⟨i.val,by omega⟩ := by
  rw [signedBits_shifted_sign_magnitude]
  have hq : ¬B-1-i.val<q := by omega
  have hexp : B-1-i.val-q=B-q-1-i.val := by omega
  by_cases hz : z<0 <;> simp [hq,hexp,hz]

/-- The low padded portion is all false, including coefficients zero or negative. -/
theorem signedConstant_padding (B q : ℕ) (z : ℤ) (i : Fin B) (hi : B-q ≤ i.val) :
    signedBits B (z*(2 : ℤ)^q) i=false := by
  rw [signedBits_shifted_sign_magnitude,ite_eq_left (by omega)]

end Autoformalization.ReLUQuadrature
