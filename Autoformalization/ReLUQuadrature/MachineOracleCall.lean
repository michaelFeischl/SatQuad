module

public import Autoformalization.ReLUQuadrature.MachineExecution
public import Autoformalization.ReLUQuadrature.Semantics.CountingCNFEncode

/-! One actual oracle call, preserving the caller's memory and recording exactly its real query. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- The oracle interaction alone; continuation, answer processing and halting are separate. -/
def oracleCallPrefix : Program := [.callOracle]

/-- Literal state transition of the single instruction at PC0. -/
def oracleCallResult (oracle : Oracle) (frame : MachineState) : MachineState :=
  { frame with
    pc := 1
    answer := oracle.answer frame.queryRev.reverse
    queriesRev := frame.queryRev.reverse :: frame.queriesRev
    elapsed := frame.elapsed + 3 + 2 * frame.queryRev.length +
      (oracle.answer frame.queryRev.reverse).length + oracle.cost frame.queryRev.reverse }

/-- Execute the call from the actual caller state; no query initialization is supplied. -/
theorem machineSteps_oracleCall (tail : Program) (oracle : Oracle) (frame : MachineState)
    (hpc : frame.pc = 0) (hh : frame.halted = false) :
    machineSteps (oracleCallPrefix ++ tail) oracle 1 frame = some (oracleCallResult oracle frame) := by
  simp [machineSteps, machineStep, oracleCallPrefix, oracleCallResult, hpc, hh,
    instructionCost, Instruction.immediates, wordLength]
  omega

/-- Full frame, exact query-history append and exact charged transmission/oracle cost. -/
theorem machineSteps_oracleCall_spec (tail : Program) (oracle : Oracle) (frame : MachineState)
    (hpc : frame.pc = 0) (hh : frame.halted = false) :
    ∃ result,
      machineSteps (oracleCallPrefix ++ tail) oracle 1 frame = some result ∧
      result.pc = 1 ∧ result.halted = false ∧ result.memory = frame.memory ∧
      result.input = frame.input ∧ result.outputRev = frame.outputRev ∧
      result.queryRev = frame.queryRev ∧
      result.answer = oracle.answer frame.queryRev.reverse ∧
      result.queries = frame.queries ++ [frame.queryRev.reverse] ∧
      result.elapsed = frame.elapsed + 3 + 2 * frame.queryRev.length +
        (oracle.answer frame.queryRev.reverse).length + oracle.cost frame.queryRev.reverse := by
  refine ⟨oracleCallResult oracle frame, machineSteps_oracleCall tail oracle frame hpc hh, ?_⟩
  simp [oracleCallResult, MachineState.queries, hh]

/-- Counting specialization consumes the source oracle premise and the caller's actual encoded query. -/
theorem machineSteps_oracleCall_counting (tail : Program) (oracle : Oracle) (frame : MachineState)
    (β : CountingCNF) (hpc : frame.pc = 0) (hh : frame.halted = false)
    (hq : frame.queryRev.reverse = β.encode)
    (hanswer : ∀ γ : CountingCNF, oracle.answer γ.encode = encodeNat γ.modelCount) :
    ∃ result,
      machineSteps (oracleCallPrefix ++ tail) oracle 1 frame = some result ∧
      result.pc = 1 ∧ result.halted = false ∧ result.memory = frame.memory ∧
      result.input = frame.input ∧ result.outputRev = frame.outputRev ∧
      result.queryRev = frame.queryRev ∧ result.answer = encodeNat β.modelCount ∧
      result.queries = frame.queries ++ [β.encode] ∧
      result.elapsed = frame.elapsed + 3 + 2 * β.encode.length +
        (encodeNat β.modelCount).length + oracle.cost β.encode := by
  obtain ⟨r,hr,hpc',hh',hm,hi,ho,hq',ha,hist,hcost⟩ :=
    machineSteps_oracleCall_spec tail oracle frame hpc hh
  have hlen : frame.queryRev.length = β.encode.length := by
    simpa only [List.length_reverse] using congrArg List.length hq
  refine ⟨r,hr,hpc',hh',hm,hi,ho,hq',?_,?_,?_⟩
  · simpa only [hq,hanswer] using ha
  · simpa only [hq] using hist
  · simpa only [hlen,hq,hanswer] using hcost

end Autoformalization.ReLUQuadrature
