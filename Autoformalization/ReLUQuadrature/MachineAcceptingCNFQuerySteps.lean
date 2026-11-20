module

public import Autoformalization.ReLUQuadrature.MachineClauseCount
public import Autoformalization.ReLUQuadrature.MachineClauseRecordsQuery

/-! Literal setup, header, and assertion blocks for the accepting-CNF query. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def acceptingCNFSetupInstructions : Program := [.copy 5 19, .copy 6 18]
def acceptingCNFHeaderInstructions : Program :=
  [.literal 7 1, .add 4 4 7, .writeNatQuery 17, .writeNatQuery 4,
   .copy 12 19, .copy 13 18, .copy 8 16]
def acceptingCNFAssertionInstructions : Program :=
  [.literal 11 1, .writeNatQuery 11, .writeNatQuery 20, .writeQuery 11]

def acceptingCNFQueryPrefix : Program :=
  acceptingCNFSetupInstructions ++ relocateProgram 2 clauseCountPrefix ++
    acceptingCNFHeaderInstructions ++ relocateProgram 19 clauseRecordsQueryPrefix ++
    acceptingCNFAssertionInstructions

theorem acceptingCNFQueryPrefix_length : acceptingCNFQueryPrefix.length = 83 := by decide

def acceptingCNFSetupResult (s : MachineState) : MachineState :=
  { (s.write 5 (s.memory 19)).write 6 (s.memory 18) with
    pc := 2
    elapsed := s.elapsed + 25 + wordLength (s.memory 19) + wordLength (s.memory 18)
    halted := false }

theorem machineSteps_acceptingCNF_setup (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    machineSteps (acceptingCNFSetupInstructions ++ tail) oracle 2 s =
      some (acceptingCNFSetupResult s) := by
  simp [machineSteps, machineStep, acceptingCNFSetupInstructions, acceptingCNFSetupResult,
    hpc, hh, MachineState.write, instructionCost, Instruction.immediates, wordLength]
  omega

def acceptingCNFHeaderCost (s : MachineState) : ℕ :=
  95 + wordLength (s.memory 4) + 2 * (s.memory 17).bits.length + wordLength (s.memory 17) +
    2 * (s.memory 4 + 1).bits.length + wordLength (s.memory 4 + 1) +
    wordLength (s.memory 19) + wordLength (s.memory 18) + wordLength (s.memory 16)

def acceptingCNFHeaderResult (s : MachineState) : MachineState :=
  { (((((s.write 7 1).write 4 (s.memory 4 + 1)).write 12 (s.memory 19)).write 13
      (s.memory 18)).write 8 (s.memory 16)) with
    pc := 7
    queryRev := (encodeNat (s.memory 17) ++ encodeNat (s.memory 4 + 1)).reverse ++ s.queryRev
    elapsed := s.elapsed + acceptingCNFHeaderCost s
    halted := false }

private def headerMid (s : MachineState) : MachineState :=
  { (s.write 7 1).write 4 (s.memory 4 + 1) with
    pc := 2
    elapsed := s.elapsed + 23 + wordLength (s.memory 4)
    halted := false }

private theorem machineSteps_header_init (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    machineSteps (acceptingCNFHeaderInstructions ++ tail) oracle 2 s = some (headerMid s) := by
  simp [machineSteps, machineStep, acceptingCNFHeaderInstructions, headerMid,
    hpc, hh, MachineState.write, instructionCost, Instruction.immediates, wordLength]
  omega

private theorem machineSteps_header_finish (tail : Program) (oracle : Oracle) (s : MachineState) :
    machineSteps (acceptingCNFHeaderInstructions ++ tail) oracle 5 (headerMid s) =
      some (acceptingCNFHeaderResult s) := by
  simp [machineSteps, machineStep, acceptingCNFHeaderInstructions, headerMid,
    acceptingCNFHeaderResult, acceptingCNFHeaderCost, MachineState.write,
    instructionCost, Instruction.immediates, wordLength, List.reverse_append, List.append_assoc]
  omega

theorem machineSteps_acceptingCNF_header (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    machineSteps (acceptingCNFHeaderInstructions ++ tail) oracle 7 s =
      some (acceptingCNFHeaderResult s) := by
  rw [show 7 = 2 + 5 from rfl, machineSteps_add,
    machineSteps_header_init tail oracle s hpc hh, Option.bind_some, machineSteps_header_finish]

def acceptingCNFAssertionResult (s : MachineState) : MachineState :=
  { s.write 11 1 with
    pc := 4
    queryRev := (encodeNat 1 ++ encodeNat (s.memory 20) ++ [true]).reverse ++ s.queryRev
    elapsed := s.elapsed + 44 + 2 * (s.memory 20).bits.length + wordLength (s.memory 20)
    halted := false }

theorem machineSteps_acceptingCNF_assertion (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    machineSteps (acceptingCNFAssertionInstructions ++ tail) oracle 4 s =
      some (acceptingCNFAssertionResult s) := by
  simp [machineSteps, machineStep, acceptingCNFAssertionInstructions, acceptingCNFAssertionResult,
    hpc, hh, MachineState.write, instructionCost, Instruction.immediates, wordLength,
    List.reverse_append, List.append_assoc]
  omega

/-- Header bytes charge both actual canonical words and all seven instructions. -/
theorem acceptingCNFHeaderCost_le (s : MachineState) (cap : ℕ)
    (hc : s.memory 4 + 1 ≤ cap) (hn : s.memory 17 ≤ cap)
    (hp : s.memory 19 ≤ cap) (hg : s.memory 18 ≤ cap) (hm : s.memory 16 ≤ cap) :
    acceptingCNFHeaderCost s ≤ 105 * wordLength cap := by
  have h0 := wordLength_mono (show s.memory 4 ≤ cap by omega)
  have h1 := wordLength_mono hc
  have h2 := wordLength_mono hn
  have h3 := wordLength_mono hp
  have h4 := wordLength_mono hg
  have h5 := wordLength_mono hm
  have hb1 := bits_length_le_wordLength_of_le hc
  have hb2 := bits_length_le_wordLength_of_le hn
  have hw := wordLength_pos cap
  unfold acceptingCNFHeaderCost
  omega

theorem acceptingCNFSetupResult_memory (s : MachineState) (a : ℕ) (h5 : a ≠ 5) (h6 : a ≠ 6) :
    (acceptingCNFSetupResult s).memory a = s.memory a := by
  simp [acceptingCNFSetupResult, MachineState.write, h5, h6]

theorem acceptingCNFHeaderResult_memory (s : MachineState) (a : ℕ)
    (ha : a < 4 ∨ 15 < a) : (acceptingCNFHeaderResult s).memory a = s.memory a := by
  simp [acceptingCNFHeaderResult, MachineState.write, show a ≠ 4 by omega,
    show a ≠ 7 by omega, show a ≠ 8 by omega, show a ≠ 12 by omega, show a ≠ 13 by omega]

theorem acceptingCNFAssertionResult_memory (s : MachineState) (a : ℕ) (ha : a ≠ 11) :
    (acceptingCNFAssertionResult s).memory a = s.memory a := by
  simp [acceptingCNFAssertionResult, MachineState.write, ha]

/-- Returning a local block to its actual entry PC retains the complete state. -/
theorem acceptingCNF_relocate_entry (s : MachineState) (pc : ℕ) (hpc : s.pc = pc) :
    ({s with pc := 0} : MachineState).relocate pc s.elapsed = s := by
  cases s
  simp_all [MachineState.relocate]

end Autoformalization.ReLUQuadrature
