module

public import Autoformalization.ReLUQuadrature.MachineExecution

/-! Actual final halting, including the cost of flushing the complete output. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Literal final transition; all memory and streams are inherited from the caller. -/
def haltResult (frame : MachineState) : MachineState :=
  { frame with
    pc := frame.pc+1
    halted := true
    elapsed := frame.elapsed+1+wordLength frame.pc+wordLength (frame.pc+1)+frame.outputRev.length }

/-- The halt instruction is fetched at the actual end of the preceding code. -/
theorem machineSteps_halt (pre tail : Program) (oracle : Oracle) (frame : MachineState)
    (hpc : frame.pc=pre.length) (hh : frame.halted=false) :
    machineSteps (pre++(.halt::tail)) oracle 1 frame=some (haltResult frame) := by
  simp [machineSteps,machineStep,hpc,hh,
    instructionCost,Instruction.immediates,haltResult,Nat.add_assoc]

/-- A proved executed prefix followed by the actual halt yields a successful bounded run. -/
theorem machineRunFrom_halt_after (pre tail : Program) (oracle : Oracle)
    (fuel : ℕ) (initial frame : MachineState)
    (hexec : machineSteps (pre++(.halt::tail)) oracle fuel initial=some frame)
    (hpc : frame.pc=pre.length) (hh : frame.halted=false) :
    machineRunFrom (pre++(.halt::tail)) oracle (fuel+1) initial=some (haltResult frame) := by
  apply machineRunFrom_of_steps
  · rw [machineSteps_add,hexec,Option.bind_some]
    exact machineSteps_halt pre tail oracle frame hpc hh
  · rfl

end Autoformalization.ReLUQuadrature
