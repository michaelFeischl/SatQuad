module

public import Autoformalization.ReLUQuadrature.MachineAcceptingCNFQuery
public import Autoformalization.ReLUQuadrature.MachineBufferSwap
public import Autoformalization.ReLUQuadrature.MachineProgramExtension

/-! Actual accepting-CNF output by exchanging the literal writer instructions of the verified serializer. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- The actual fixed serializer contains no oracle call, halt or asymmetric query clearing. -/
theorem acceptingCNFQueryPrefix_bufferSymmetric : acceptingCNFQueryPrefix.bufferSymmetric := by
  simp [Program.bufferSymmetric, acceptingCNFQueryPrefix, acceptingCNFSetupInstructions,
    acceptingCNFHeaderInstructions, acceptingCNFAssertionInstructions, clauseCountPrefix,
    clauseRecordsQueryPrefix, clauseRecordsReadInstructions, relocateProgram, Instruction.relocate,
    andClauseInstructions, notClauseInstructions, fixedClauseInstructions, Instruction.bufferSymmetric]

/-- Swap each actual writer opcode; this performs no run-time buffer copy. -/
def acceptingCNFOutputPrefix : Program := acceptingCNFQueryPrefix.map Instruction.swapBuffers

theorem acceptingCNFOutputPrefix_length : acceptingCNFOutputPrefix.length = 83 := by
  simp only [acceptingCNFOutputPrefix, List.length_map, acceptingCNFQueryPrefix_length]

/-- The transformed literal program appends the real CNF encoding to output, at the original cost.
Metadata and gate RAM must be actually present; the arbitrary continuation is not executed. -/
theorem machineSteps_acceptingCNF_output (tail : Program) (oracle : Oracle) (s : MachineState)
    {m : ℕ} (c : BooleanCircuit m 1) (pointer cap : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (hm : s.memory 16 = m) (hn : s.memory 17 = c.wires)
    (hg : s.memory 18 = c.gateCount) (hpreg : s.memory 19 = pointer)
    (hout : s.memory 20 = (c.outputs 0).val)
    (hp : 32 ≤ pointer) (hcap : pointer + c.chain.ramWords.length ≤ cap)
    (hwire : c.wires + 2 ≤ cap)
    (hmem : ∀ i : Fin c.chain.ramWords.length, s.memory (pointer + i.val) = c.chain.ramWords[i.val]) :
    ∃ steps result,
      steps ≤ 47 * c.gateCount + 19 ∧
      machineSteps (acceptingCNFOutputPrefix ++ tail) oracle steps s = some result ∧
      result.pc = 83 ∧ result.halted = false ∧
      result.outputBits = s.outputBits ++ c.acceptingCNF.encode ∧
      result.input = s.input ∧ result.answer = s.answer ∧ result.queryRev = s.queryRev ∧
      result.queriesRev = s.queriesRev ∧
      (∀ a, a < 4 ∨ 15 < a → result.memory a = s.memory a) ∧
      result.elapsed ≤ s.elapsed + 4000 * (c.gateCount + 1) * wordLength cap := by
  obtain ⟨steps,r,hsteps,hr,hp',hh',ho,hi,ha,hq,hist,hframe,hcost⟩ :=
    machineSteps_acceptingCNF_query [] oracle s.swapBuffers c pointer cap hpc hh hm hn hg hpreg
      hout hp hcap hwire hmem
  simp only [List.append_nil] at hr
  have hswap := machineSteps_swapBuffers acceptingCNFQueryPrefix oracle steps s.swapBuffers
    acceptingCNFQueryPrefix_bufferSymmetric
  simp only [MachineState.swapBuffers_swapBuffers,hr,Option.map_some] at hswap
  have hrun : machineSteps (acceptingCNFOutputPrefix ++ tail) oracle steps s = some r.swapBuffers :=
    machineSteps_append_of_success acceptingCNFOutputPrefix tail oracle steps s r.swapBuffers hswap
  exact ⟨steps,r.swapBuffers,hsteps,hrun,hp',hh',ho,hi,ha,hq,hist,hframe,hcost⟩

end Autoformalization.ReLUQuadrature
