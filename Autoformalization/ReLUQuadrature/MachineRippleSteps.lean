module

public import Autoformalization.ReLUQuadrature.MachineFullAdderTemplate

/-! Literal entry and exit instructions for one ripple generator iteration. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def rippleMachineHeader : Program :=
  [.literal 22 1, .branchZero 7 195, .sub 4 4 22, .sub 5 5 22, .sub 6 6 22,
    .load 24 4, .load 25 5, .copy 26 21]

def rippleMachineFooter : Program := [.store 6 28, .copy 21 29, .sub 7 7 22, .jump 1]

def rippleMachinePrefix : Program :=
  rippleMachineHeader ++ relocateProgram 8 fullAdderTemplatePrefix ++ rippleMachineFooter

theorem rippleMachinePrefix_length : rippleMachinePrefix.length = 195 := by
  simp [rippleMachinePrefix, rippleMachineHeader, rippleMachineFooter, fullAdderTemplatePrefix_length]

def ripplePrepareCost (s : MachineState) : ℕ :=
  122 + wordLength (s.memory 7) + wordLength (s.memory 4) + wordLength (s.memory 5) +
    wordLength (s.memory 6) + wordLength (s.memory 4 - 1) + wordLength (s.memory (s.memory 4 - 1)) +
    wordLength (s.memory 5 - 1) + wordLength (s.memory (s.memory 5 - 1)) + wordLength (s.memory 21)

def ripplePrepareResult (s : MachineState) : MachineState :=
  { (((((s.write 4 (s.memory 4 - 1)).write 5 (s.memory 5 - 1)).write 6 (s.memory 6 - 1)).write
    24 (s.memory (s.memory 4 - 1))).write 25 (s.memory (s.memory 5 - 1))).write 26 (s.memory 21) with
    pc := 8
    elapsed := s.elapsed + ripplePrepareCost s }

def rippleFooterCost (s : MachineState) : ℕ :=
  102 + wordLength (s.memory 6) + wordLength (s.memory 28) + wordLength (s.memory 29) + wordLength (s.memory 7)

def rippleFooterResult (s : MachineState) : MachineState :=
  { ((s.write (s.memory 6) (s.memory 28)).write 21 (s.memory 29)).write 7 (s.memory 7 - 1) with
    pc := 1
    elapsed := s.elapsed + rippleFooterCost s }

/-- Initialization is a real literal instruction and retains every other caller field. -/
theorem machineSteps_ripple_init (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 0) (hrun : s.halted = false) :
    machineSteps (rippleMachinePrefix ++ tail) oracle 1 s =
      some { s.write 22 1 with pc := 1, elapsed := s.elapsed + 10 } := by
  simp [rippleMachinePrefix, rippleMachineHeader, machineSteps, machineStep, hpc, hrun,
    MachineState.write, instructionCost, Instruction.immediates, wordLength]

/-- An empty loop takes the actual branch to the first instruction of the arbitrary suffix. -/
theorem machineSteps_ripple_zero (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 1) (hrun : s.halted = false) (hz : s.memory 7 = 0) :
    machineSteps (rippleMachinePrefix ++ tail) oracle 1 s =
      some { s with pc := 195, elapsed := s.elapsed + 17 } := by
  simp [rippleMachinePrefix, rippleMachineHeader, machineSteps, machineStep, hpc, hrun, hz,
    instructionCost, Instruction.immediates, wordLength]

/-- The positive branch decrements the actual pointers and loads the actual input references. -/
theorem machineSteps_ripple_prepare (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 1) (hrun : s.halted = false) (hcount : s.memory 7 ≠ 0) (hone : s.memory 22 = 1)
    (hleft : 33 ≤ s.memory 4) (hright : 33 ≤ s.memory 5) :
    machineSteps (rippleMachineHeader ++ tail) oracle 7 s = some (ripplePrepareResult s) := by
  have hL4 : s.memory 4 - 1 ≠ 4 := by omega
  have hL5 : s.memory 4 - 1 ≠ 5 := by omega
  have hL6 : s.memory 4 - 1 ≠ 6 := by omega
  have hR4 : s.memory 5 - 1 ≠ 4 := by omega
  have hR5 : s.memory 5 - 1 ≠ 5 := by omega
  have hR6 : s.memory 5 - 1 ≠ 6 := by omega
  have hR24 : s.memory 5 - 1 ≠ 24 := by omega
  simp [rippleMachineHeader, ripplePrepareResult, ripplePrepareCost, machineSteps, machineStep,
    hpc, hrun, hcount, hone, MachineState.write, instructionCost, Instruction.immediates,
    hL4, hL5, hL6, hR4, hR5, hR6, hR24, wordLength]
  omega

/-- The fixed footer stores the sum reference and carries the actual full-adder carry to the loop head. -/
theorem machineSteps_ripple_footer (pre tail : Program) (hp : pre.length = 191) (oracle : Oracle)
    (s : MachineState) (hpc : s.pc = 191) (hrun : s.halted = false) (hone : s.memory 22 = 1)
    (haddr : 32 ≤ s.memory 6) :
    machineSteps (pre ++ rippleMachineFooter ++ tail) oracle 4 s = some (rippleFooterResult s) := by
  have h7 : 7 ≠ s.memory 6 := by omega
  have h22 : 22 ≠ s.memory 6 := by omega
  have h29 : 29 ≠ s.memory 6 := by omega
  simp [rippleMachineFooter, rippleFooterResult, rippleFooterCost, machineSteps, machineStep,
    hpc, hrun, hone, MachineState.write, instructionCost, Instruction.immediates,
    List.getElem?_append, hp, h7, h22, h29, wordLength]
  omega

/-- Preparation changes only the six named registers. -/
theorem ripplePrepareResult_memory (s : MachineState) (i : ℕ)
    (h4 : i ≠ 4) (h5 : i ≠ 5) (h6 : i ≠ 6) (h24 : i ≠ 24) (h25 : i ≠ 25) (h26 : i ≠ 26) :
    (ripplePrepareResult s).memory i = s.memory i := by
  simp [ripplePrepareResult, MachineState.write, h4, h5, h6, h24, h25, h26]

/-- Literal records loaded by the current iteration, before any record or sum writes. -/
def rippleIterationWords (s : MachineState) : List ℕ :=
  (BooleanCircuit.fullAdder.chain.spliceRecords (s.memory 8)
    ![s.memory (s.memory 4 - 1), s.memory (s.memory 5 - 1), s.memory 21]).flatMap GateRecord.words

theorem ripplePrepareResult_words (s : MachineState) :
    fullAdderTemplateWords (ripplePrepareResult s) = rippleIterationWords s := by
  unfold fullAdderTemplateWords rippleIterationWords
  rw [ripplePrepareResult_memory s 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  congr 2
  funext i
  fin_cases i <;> simp [ripplePrepareResult, MachineState.write]

theorem rippleIterationWords_length (s : MachineState) : (rippleIterationWords s).length = 48 := by
  rw [← ripplePrepareResult_words, fullAdderTemplateWords_length]

theorem ripplePrepareCost_le (s : MachineState) (cap : ℕ)
    (hcount : s.memory 7 ≤ cap) (h4 : s.memory 4 ≤ cap) (h5 : s.memory 5 ≤ cap)
    (h6 : s.memory 6 ≤ cap) (hL : s.memory (s.memory 4 - 1) ≤ cap)
    (hR : s.memory (s.memory 5 - 1) ≤ cap) (hcarry : s.memory 21 ≤ cap) :
    ripplePrepareCost s ≤ 131 * wordLength cap := by
  have hp := wordLength_pos cap
  have w7 := wordLength_mono hcount
  have w4 := wordLength_mono h4
  have w5 := wordLength_mono h5
  have w6 := wordLength_mono h6
  have wL := wordLength_mono hL
  have wR := wordLength_mono hR
  have wc := wordLength_mono hcarry
  have w4' := wordLength_mono (show s.memory 4 - 1 ≤ cap by omega)
  have w5' := wordLength_mono (show s.memory 5 - 1 ≤ cap by omega)
  unfold ripplePrepareCost
  omega

theorem rippleFooterCost_le (s : MachineState) (cap : ℕ)
    (h6 : s.memory 6 ≤ cap) (hsum : s.memory 28 ≤ cap) (hcarry : s.memory 29 ≤ cap)
    (hcount : s.memory 7 ≤ cap) : rippleFooterCost s ≤ 106 * wordLength cap := by
  have hp := wordLength_pos cap
  have w6 := wordLength_mono h6
  have ws := wordLength_mono hsum
  have wc := wordLength_mono hcarry
  have w7 := wordLength_mono hcount
  unfold rippleFooterCost
  omega

/-- Normalizing only control and time for local replay does not alter any full-adder data postcondition. -/
theorem rippleFullAdderPost_reset_source {s t : MachineState} (pc elapsed : ℕ)
    (h : FullAdderTemplatePost { s with pc := pc, elapsed := elapsed } t) : FullAdderTemplatePost s t := by
  rcases h with ⟨hp, hh, hw, hptr, hone, hb, hs, hc, hi, ha, ho, hq, hhist, hm⟩
  exact ⟨hp, hh, hw, hptr, hone, hb, hs, hc, hi, ha, ho, hq, hhist, hm⟩

end Autoformalization.ReLUQuadrature
