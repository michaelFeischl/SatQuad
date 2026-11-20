module

public import Autoformalization.ReLUQuadrature.MachineShiftWordSteps
public import Autoformalization.ReLUQuadrature.MachineRippleLoop
public import Autoformalization.ReLUQuadrature.MultiplierGateRecords

/-! Fixed branch, raw-ripple preparation and table-pointer swap for one source multiplier digit. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def multiplierDecisionInstructions : Program := [.branchZero 24 227]
def multiplierPrepareInstructions : Program :=
  [.add 4 19 20,.add 5 23 20,.add 6 31 20,.copy 7 20]
def multiplierSwapInstructions : Program := [.copy 16 23,.copy 23 31,.copy 31 16]
def multiplierMachinePrefix : Program := shiftWordPrefix++multiplierDecisionInstructions++
  multiplierPrepareInstructions++relocateProgram 29 rippleMachinePrefix++multiplierSwapInstructions

theorem multiplierMachinePrefix_length : multiplierMachinePrefix.length=227 := by
  simp [multiplierMachinePrefix,multiplierDecisionInstructions,multiplierPrepareInstructions,
    multiplierSwapInstructions,shiftWordPrefix_length,rippleMachinePrefix_length]

def multiplierDecisionResult (s : MachineState) (bit : Bool) : MachineState :=
  {s with pc:=if bit then 25 else 227,elapsed:=s.elapsed+26}
def multiplierPrepareCost (s : MachineState) : ℕ :=
  95+wordLength (s.memory 19)+wordLength (s.memory 23)+wordLength (s.memory 31)+4*wordLength (s.memory 20)
def multiplierPrepareResult (s : MachineState) : MachineState :=
  { (((s.write 4 (s.memory 19+s.memory 20)).write 5 (s.memory 23+s.memory 20)).write
      6 (s.memory 31+s.memory 20)).write 7 (s.memory 20) with
    pc:=29,elapsed:=s.elapsed+multiplierPrepareCost s }
def multiplierSwapCost (s : MachineState) : ℕ :=
  84+2*wordLength (s.memory 23)+wordLength (s.memory 31)
def multiplierSwapResult (s : MachineState) : MachineState :=
  { ((s.write 16 (s.memory 23)).write 23 (s.memory 31)).write 31 (s.memory 23) with
    pc:=227,elapsed:=s.elapsed+multiplierSwapCost s }

theorem machineSteps_multiplier_decision (pre tail : Program) (hlen : pre.length=24)
    (o : Oracle) (s : MachineState) (bit : Bool) (hp : s.pc=24) (hh : s.halted=false)
    (hbit : s.memory 24=bit.toNat) :
    machineSteps (pre++multiplierDecisionInstructions++tail) o 1 s=some (multiplierDecisionResult s bit) := by
  cases bit <;> simp [multiplierDecisionInstructions,multiplierDecisionResult,machineSteps,machineStep,
    hp,hh,hbit,instructionCost,Instruction.immediates,wordLength,hlen]

theorem machineSteps_multiplier_prepare (pre tail : Program) (hlen : pre.length=25)
    (o : Oracle) (s : MachineState) (hp : s.pc=25) (hh : s.halted=false) :
    machineSteps (pre++multiplierPrepareInstructions++tail) o 4 s=some (multiplierPrepareResult s) := by
  simp [multiplierPrepareInstructions,multiplierPrepareResult,multiplierPrepareCost,machineSteps,machineStep,
    hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength,List.getElem?_append,hlen]
  omega

theorem machineSteps_multiplier_swap (pre tail : Program) (hlen : pre.length=224)
    (o : Oracle) (s : MachineState) (hp : s.pc=224) (hh : s.halted=false) :
    machineSteps (pre++multiplierSwapInstructions++tail) o 3 s=some (multiplierSwapResult s) := by
  simp [multiplierSwapInstructions,multiplierSwapResult,multiplierSwapCost,machineSteps,machineStep,
    hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength,List.getElem?_append,hlen]
  omega

/-- The bit input24 is scratch after the true branch's ripple call. Stable metadata are19/20/30. -/
def multiplierScratch : List ℕ :=
  [4,5,6,7,8,9,10,11,12,14,16,21,22,23,24,25,26,27,28,29,31]

theorem not_mem_multiplierScratch (i : ℕ) (hi : 32 ≤ i) : i∉multiplierScratch := by
  simp only [multiplierScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
  omega

theorem not_mem_multiplierScratch_ripple (i : ℕ) (hi : i∉multiplierScratch) : i∉rippleLoopScratch := by
  simp only [multiplierScratch,rippleLoopScratch,rippleScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi ⊢
  tauto

theorem multiplierPrepareResult_memory (s : MachineState) (i : ℕ) (hi : i∉multiplierScratch) :
    (multiplierPrepareResult s).memory i=s.memory i := by
  have h4 : i ≠ 4 := by intro he; subst i; exact hi (by decide)
  have h5 : i ≠ 5 := by intro he; subst i; exact hi (by decide)
  have h6 : i ≠ 6 := by intro he; subst i; exact hi (by decide)
  have h7 : i ≠ 7 := by intro he; subst i; exact hi (by decide)
  simp [multiplierPrepareResult,MachineState.write,h4,h5,h6,h7]

theorem multiplierSwapResult_memory (s : MachineState) (i : ℕ) (hi : i∉multiplierScratch) :
    (multiplierSwapResult s).memory i=s.memory i := by
  have h16 : i ≠ 16 := by intro he; subst i; exact hi (by decide)
  have h23 : i ≠ 23 := by intro he; subst i; exact hi (by decide)
  have h31 : i ≠ 31 := by intro he; subst i; exact hi (by decide)
  simp [multiplierSwapResult,MachineState.write,h16,h23,h31]

end Autoformalization.ReLUQuadrature
