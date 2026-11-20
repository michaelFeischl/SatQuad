module

public import Autoformalization.ReLUQuadrature.NegateGateRecords
public import Autoformalization.ReLUQuadrature.MachineNotLoop
public import Autoformalization.ReLUQuadrature.MachineConstOne
public import Autoformalization.ReLUQuadrature.MachineAddWords

/-! Closed literal program layout and real register preparation for source word negation. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def negateInitInstructions : Program := [.copy 4 19,.copy 5 23,.copy 6 20]
def negateOneInstructions : Program := [.copy 4 20,.copy 5 30]
def negateAddInstructions : Program := [.add 4 23 20,.add 5 30 20,.add 6 31 20,.copy 7 20]
def negateMachinePrefix : Program := negateInitInstructions++relocateProgram 3 notMachinePrefix++
  negateOneInstructions++relocateProgram 22 constOneMachinePrefix++negateAddInstructions++
  relocateProgram 59 addWordsMachinePrefix

theorem negateMachinePrefix_length : negateMachinePrefix.length=266 := by
  simp [negateMachinePrefix,negateInitInstructions,negateOneInstructions,negateAddInstructions,
    notMachinePrefix_length,constOneMachinePrefix_length,addWordsMachinePrefix_length]

def negateInitCost (s : MachineState) : ℕ :=
  39+wordLength (s.memory 19)+wordLength (s.memory 23)+wordLength (s.memory 20)
def negateInitResult (s : MachineState) : MachineState :=
  { ((s.write 4 (s.memory 19)).write 5 (s.memory 23)).write 6 (s.memory 20) with
    pc:=3,elapsed:=s.elapsed+negateInitCost s }
def negateOneCost (s : MachineState) : ℕ :=
  40+wordLength (s.memory 20)+wordLength (s.memory 30)
def negateOneResult (s : MachineState) : MachineState :=
  { (s.write 4 (s.memory 20)).write 5 (s.memory 30) with
    pc:=22,elapsed:=s.elapsed+negateOneCost s }
def negateAddCost (s : MachineState) : ℕ :=
  103+wordLength (s.memory 23)+wordLength (s.memory 30)+wordLength (s.memory 31)+4*wordLength (s.memory 20)
def negateAddResult (s : MachineState) : MachineState :=
  { (((s.write 4 (s.memory 23+s.memory 20)).write 5 (s.memory 30+s.memory 20)).write
      6 (s.memory 31+s.memory 20)).write 7 (s.memory 20) with
    pc:=59,elapsed:=s.elapsed+negateAddCost s }

theorem machineSteps_negate_init (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (negateInitInstructions++tail) o 3 s=some (negateInitResult s) := by
  simp [negateInitInstructions,negateInitResult,negateInitCost,machineSteps,machineStep,hp,hh,
    instructionCost,Instruction.immediates,wordLength,MachineState.write]
  omega

theorem machineSteps_negate_one_prepare (pre tail : Program) (hlen : pre.length=20)
    (o : Oracle) (s : MachineState) (hp : s.pc=20) (hh : s.halted=false) :
    machineSteps (pre++negateOneInstructions++tail) o 2 s=some (negateOneResult s) := by
  simp [negateOneInstructions,negateOneResult,negateOneCost,machineSteps,machineStep,hp,hh,
    instructionCost,Instruction.immediates,wordLength,MachineState.write,List.getElem?_append,hlen]
  omega

theorem machineSteps_negate_add_prepare (pre tail : Program) (hlen : pre.length=55)
    (o : Oracle) (s : MachineState) (hp : s.pc=55) (hh : s.halted=false) :
    machineSteps (pre++negateAddInstructions++tail) o 4 s=some (negateAddResult s) := by
  simp [negateAddInstructions,negateAddResult,negateAddCost,machineSteps,machineStep,hp,hh,
    instructionCost,Instruction.immediates,wordLength,MachineState.write,List.getElem?_append,hlen]
  omega

/-- All mutable registers of the three actual generators and their literal preparations. -/
def negateScratch : List ℕ :=
  [4,5,6,7,8,9,10,11,12,14,16,17,18,21,22,24,25,26,27,28,29]

theorem not_mem_negateScratch (i : ℕ) (hi : 32 ≤ i) : i∉negateScratch := by
  simp only [negateScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
  omega

theorem not_mem_negateScratch_not (i : ℕ) (hi : i∉negateScratch) : i∉notScratch := by
  simp only [negateScratch,notScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi ⊢
  tauto

theorem not_mem_negateScratch_const (i : ℕ) (hi : i∉negateScratch) : i∉constOneScratch := by
  simp only [negateScratch,constOneScratch,constOneGateScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi ⊢
  tauto

theorem not_mem_negateScratch_add (i : ℕ) (hi : i∉negateScratch) : i∉rippleLoopScratch := by
  simp only [negateScratch,rippleLoopScratch,rippleScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi ⊢
  tauto

end Autoformalization.ReLUQuadrature
