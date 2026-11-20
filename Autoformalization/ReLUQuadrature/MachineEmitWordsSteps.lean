module

public import Autoformalization.ReLUQuadrature.MachineLoops
public import Autoformalization.ReLUQuadrature.EncodingSize

/-! Actual RAM-word-list output: literal header, read/write iteration and exit. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def emitWordsPrefix : Program :=
  [.writeNatOutput 4,.literal 7 1,.branchZero 4 8,.load 6 5,
   .writeNatOutput 6,.add 5 5 7,.sub 4 4 7,.jump 2]

def emitWordsState (frame : MachineState) (pc pointer remaining carry elapsed : ℕ)
    (bytes : List Bool) : MachineState :=
  { frame with
    pc:=pc
    memory:=fun a => if a=4 then remaining else if a=5 then pointer else
      if a=6 then carry else if a=7 then 1 else frame.memory a
    elapsed:=elapsed
    outputRev:=bytes.reverse++frame.outputRev
    halted:=false }

def emitWordsInitResult (s : MachineState) : MachineState :=
  { s.write 7 1 with
    pc:=2
    outputRev:=(encodeNat (s.memory 4)).reverse++s.outputRev
    elapsed:=s.elapsed+16+2*(s.memory 4).bits.length+wordLength (s.memory 4) }

theorem machineSteps_emitWords_init (tail : Program) (oracle : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (emitWordsPrefix++tail) oracle 2 s=some (emitWordsInitResult s) := by
  simp [emitWordsPrefix,emitWordsInitResult,machineSteps,machineStep,hp,hh,
    instructionCost,Instruction.immediates,wordLength,MachineState.write]
  omega

theorem machineSteps_emitWords_zero (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer carry elapsed : ℕ) (bytes : List Bool) :
    machineSteps (emitWordsPrefix++tail) oracle 1 (emitWordsState frame 2 pointer 0 carry elapsed bytes)=
      some (emitWordsState frame 8 pointer 0 carry (elapsed+14) bytes) := by
  simp [emitWordsPrefix,emitWordsState,machineSteps,machineStep,
    instructionCost,Instruction.immediates,wordLength]

def emitWordsIterationCost (pointer count value : ℕ) : ℕ :=
  83+2*wordLength count+2*wordLength pointer+2*wordLength value+2*value.bits.length

theorem machineSteps_emitWords_iteration (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer remaining carry elapsed : ℕ) (bytes : List Bool)
    (hp : 32≤pointer) (hc : 0<remaining) :
    machineSteps (emitWordsPrefix++tail) oracle 6
      (emitWordsState frame 2 pointer remaining carry elapsed bytes)=
      some (emitWordsState frame 2 (pointer+1) (remaining-1) (frame.memory pointer)
        (elapsed+emitWordsIterationCost pointer remaining (frame.memory pointer))
        (bytes++encodeNat (frame.memory pointer))) := by
  simp [emitWordsPrefix,emitWordsState,emitWordsIterationCost,machineSteps,machineStep,
    instructionCost,Instruction.immediates,wordLength,MachineState.write,
    show remaining≠0 by omega,show pointer≠4 by omega,show pointer≠5 by omega,
    show pointer≠6 by omega,show pointer≠7 by omega,List.reverse_append,List.append_assoc]
  constructor
  · funext a
    by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;> by_cases h7 : a=7 <;> simp_all
  · omega

theorem emitWordsIterationCost_le (pointer count value cap : ℕ)
    (hp : pointer≤cap) (hc : count≤cap) (hv : value≤cap) :
    emitWordsIterationCost pointer count value≤91*wordLength cap := by
  have h1 := wordLength_mono hp
  have h2 := wordLength_mono hc
  have h3 := wordLength_mono hv
  have h4 := bits_length_le_wordLength_of_le hv
  have hW := wordLength_pos cap
  unfold emitWordsIterationCost
  omega

end Autoformalization.ReLUQuadrature
