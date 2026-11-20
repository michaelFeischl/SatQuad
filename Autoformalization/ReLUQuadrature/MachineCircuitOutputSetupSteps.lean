module

public import Autoformalization.ReLUQuadrature.MachineBlockExecution

/-! Actual final circuit serializer controls from persistent metadata and the emitted-wire count. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def circuitOutputSetupPrefix : Program :=
  [.literal 4 1,.add 4 0 4,.load 1 4,
   .literal 4 20,.add 4 0 4,.load 17 4,.load 0 0,.sub 16 8 0]

theorem circuitOutputSetupPrefix_length : circuitOutputSetupPrefix.length=8 := rfl

def circuitOutputSetupCost (E m k G N : ℕ) : ℕ :=
  112+3*wordLength E+wordLength (E+1)+wordLength k+wordLength (E+20)+
    wordLength G+2*wordLength m+wordLength N

def circuitOutputSetupResult (s : MachineState) (E m k G N : ℕ) : MachineState :=
  {((((s.write 4 (E+20)).write 1 k).write 17 G).write 0 m).write 16 (N-m) with
    pc:=8,elapsed:=s.elapsed+circuitOutputSetupCost E m k G N}

private def circuitOutputLoadKResult (s : MachineState) (E k : ℕ) : MachineState :=
  {(s.write 4 (E+1)).write 1 k with
    pc:=3,elapsed:=s.elapsed+30+wordLength E+wordLength (E+1)+wordLength k}

private theorem machineSteps_circuitOutput_loadK (tail : Program) (o : Oracle) (s : MachineState)
    (E k : ℕ) (hp : s.pc=0) (hh : s.halted=false) (h0 : s.memory 0=E)
    (hE : 32 ≤ E) (hk : s.memory (E+1)=k) :
    machineSteps (circuitOutputSetupPrefix++tail) o 3 s=some (circuitOutputLoadKResult s E k) := by
  simp [circuitOutputSetupPrefix,circuitOutputLoadKResult,machineSteps,machineStep,hp,hh,h0,
    MachineState.write,instructionCost,Instruction.immediates,wordLength,show E+1≠4 by omega,hk]
  constructor
  · funext a
    by_cases ha : a=4 <;> simp [ha]
  · omega

private def circuitOutputLoadGResult (s : MachineState) (E G : ℕ) : MachineState :=
  {(s.write 4 (E+20)).write 17 G with
    pc:=6,elapsed:=s.elapsed+54+wordLength E+wordLength (E+20)+wordLength G}

private theorem machineSteps_circuitOutput_loadG (tail : Program) (o : Oracle) (s : MachineState)
    (E G : ℕ) (hp : s.pc=3) (hh : s.halted=false) (h0 : s.memory 0=E)
    (hE : 32 ≤ E) (hG : s.memory (E+20)=G) :
    machineSteps (circuitOutputSetupPrefix++tail) o 3 s=some (circuitOutputLoadGResult s E G) := by
  simp [circuitOutputSetupPrefix,circuitOutputLoadGResult,machineSteps,machineStep,hp,hh,h0,
    MachineState.write,instructionCost,Instruction.immediates,wordLength,show E+20≠4 by omega,hG]
  constructor
  · funext a
    by_cases ha : a=4 <;> simp [ha]
  · omega

private def circuitOutputLoadMResult (s : MachineState) (E m N : ℕ) : MachineState :=
  {(s.write 0 m).write 16 (N-m) with
    pc:=8,elapsed:=s.elapsed+28+wordLength E+2*wordLength m+wordLength N}

private theorem machineSteps_circuitOutput_loadM (tail : Program) (o : Oracle) (s : MachineState)
    (E m N : ℕ) (hp : s.pc=6) (hh : s.halted=false) (h0 : s.memory 0=E)
    (h8 : s.memory 8=N) (hm : s.memory E=m) :
    machineSteps (circuitOutputSetupPrefix++tail) o 2 s=some (circuitOutputLoadMResult s E m N) := by
  simp [circuitOutputSetupPrefix,circuitOutputLoadMResult,machineSteps,machineStep,hp,hh,h0,h8,
    MachineState.write,instructionCost,Instruction.immediates,wordLength,hm]
  omega

theorem machineSteps_circuitOutput_setup (tail : Program) (o : Oracle) (s : MachineState)
    (E m k G N : ℕ) (hp : s.pc=0) (hh : s.halted=false) (h0 : s.memory 0=E)
    (h8 : s.memory 8=N) (hE : 32 ≤ E) (hm : s.memory E=m)
    (hk : s.memory (E+1)=k) (hG : s.memory (E+20)=G) :
    machineSteps (circuitOutputSetupPrefix++tail) o 8 s=some (circuitOutputSetupResult s E m k G N) := by
  let t := circuitOutputLoadKResult s E k
  have tm (a : ℕ) (h4 : a≠4) (h1 : a≠1) : t.memory a=s.memory a := by
    simp [t,circuitOutputLoadKResult,MachineState.write,h4,h1]
  let u := circuitOutputLoadGResult t E G
  have um (a : ℕ) (h4 : a≠4) (h1 : a≠1) (h17 : a≠17) : u.memory a=s.memory a := by
    simp only [u,circuitOutputLoadGResult,MachineState.write,h4,h17,↓reduceIte]
    exact tm a h4 h1
  rw [show (8:ℕ)=3+(3+2) from rfl,machineSteps_add,
    machineSteps_circuitOutput_loadK tail o s E k hp hh h0 hE hk,Option.bind_some,
    machineSteps_add,machineSteps_circuitOutput_loadG tail o t E G rfl hh
      ((tm 0 (by decide) (by decide)).trans h0) hE ((tm _ (by omega) (by omega)).trans hG),Option.bind_some,
    machineSteps_circuitOutput_loadM tail o u E m N rfl hh
      ((um 0 (by decide) (by decide) (by decide)).trans h0)
      ((um 8 (by decide) (by decide) (by decide)).trans h8)
      ((um E (by omega) (by omega) (by omega)).trans hm)]
  simp only [u,t,circuitOutputLoadMResult,circuitOutputLoadGResult,circuitOutputLoadKResult,
    circuitOutputSetupResult,circuitOutputSetupCost]
  congr 2
  · funext a
    by_cases h4 : a=4 <;> simp [MachineState.write,h4]
  · omega

end Autoformalization.ReLUQuadrature
