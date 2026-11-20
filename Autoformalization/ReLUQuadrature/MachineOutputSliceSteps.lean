module

public import Autoformalization.ReLUQuadrature.MachineBlockExecution

/-! Actual computation of the MSB-first output slice's RAM address. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Read fractional precision and output-table address from the real metadata. -/
def outputSlicePrefix : Program :=
  [.literal 4 3,.add 4 0 4,.load 4 4,.add 4 17 4,.sub 4 20 4,
   .literal 5 9,.add 5 0 5,.load 5 5,.add 18 5 4]

theorem outputSlicePrefix_length : outputSlicePrefix.length=9 := rfl

def outputSliceCost (E f q B O : ℕ) : ℕ :=
  144+2*wordLength E+wordLength (E+3)+2*wordLength f+wordLength q+
    wordLength B+wordLength (q+f)+wordLength (E+9)+2*wordLength O+wordLength (B-(q+f))

def outputSliceResult (s : MachineState) (E f q B O : ℕ) : MachineState :=
  {((s.write 4 (B-(q+f))).write 5 O).write 18 (O+(B-(q+f))) with
    pc:=9,elapsed:=s.elapsed+outputSliceCost E f q B O}

private def outputSliceOffsetResult (s : MachineState) (E f q B : ℕ) : MachineState :=
  {s.write 4 (B-(q+f)) with
    pc:=5,elapsed:=s.elapsed+72+wordLength E+wordLength (E+3)+2*wordLength f+
      wordLength q+wordLength B+wordLength (q+f)}

private theorem machineSteps_outputSlice_offset (tail : Program) (o : Oracle) (s : MachineState)
    (E f q B : ℕ) (hp : s.pc=0) (hh : s.halted=false)
    (h0 : s.memory 0=E) (h17 : s.memory 17=q) (h20 : s.memory 20=B)
    (hE : 32≤E) (hf : s.memory (E+3)=f) :
    machineSteps (outputSlicePrefix++tail) o 5 s=some (outputSliceOffsetResult s E f q B) := by
  simp [outputSlicePrefix,outputSliceOffsetResult,machineSteps,machineStep,hp,hh,
    h0,h17,h20,MachineState.write,instructionCost,Instruction.immediates,wordLength,
    show E+3≠4 by omega,hf]
  constructor
  · funext a
    by_cases ha : a=4 <;> simp [ha]
  · omega

private def outputSliceAddressResult (s : MachineState) (E O : ℕ) : MachineState :=
  {(s.write 5 O).write 18 (O+s.memory 4) with
    pc:=9,elapsed:=s.elapsed+72+wordLength E+wordLength (E+9)+2*wordLength O+wordLength (s.memory 4)}

private theorem machineSteps_outputSlice_address (tail : Program) (o : Oracle) (s : MachineState)
    (E O : ℕ) (hp : s.pc=5) (hh : s.halted=false) (h0 : s.memory 0=E)
    (hE : 32≤E) (hO : s.memory (E+9)=O) :
    machineSteps (outputSlicePrefix++tail) o 4 s=some (outputSliceAddressResult s E O) := by
  simp [outputSlicePrefix,outputSliceAddressResult,machineSteps,machineStep,hp,hh,
    h0,MachineState.write,instructionCost,Instruction.immediates,wordLength,
    show E+9≠5 by omega,hO]
  constructor
  · funext a
    by_cases ha : a=5 <;> simp [ha]
  · omega

theorem machineSteps_outputSlice (tail : Program) (o : Oracle) (s : MachineState)
    (E f q B O : ℕ) (hp : s.pc=0) (hh : s.halted=false)
    (h0 : s.memory 0=E) (h17 : s.memory 17=q) (h20 : s.memory 20=B)
    (hE : 32≤E) (hf : s.memory (E+3)=f) (hO : s.memory (E+9)=O) :
    machineSteps (outputSlicePrefix++tail) o 9 s=some (outputSliceResult s E f q B O) := by
  let t := outputSliceOffsetResult s E f q B
  have h0t : t.memory 0=E := by simp [t,outputSliceOffsetResult,MachineState.write,h0]
  have hOt : t.memory (E+9)=O := by
    simp [t,outputSliceOffsetResult,MachineState.write,show E+9≠4 by omega,hO]
  rw [show (9:ℕ)=5+4 from rfl,machineSteps_add,
    machineSteps_outputSlice_offset tail o s E f q B hp hh h0 h17 h20 hE hf,Option.bind_some]
  rw [machineSteps_outputSlice_address tail o t E O rfl hh h0t hE hOt]
  simp only [t,outputSliceAddressResult,outputSliceOffsetResult,outputSliceResult,outputSliceCost,
    MachineState.write,↓reduceIte]
  congr 2
  omega

end Autoformalization.ReLUQuadrature
