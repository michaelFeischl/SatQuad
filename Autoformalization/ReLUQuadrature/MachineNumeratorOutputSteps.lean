module

public import Autoformalization.ReLUQuadrature.MachineNumeratorInit
public import Autoformalization.ReLUQuadrature.MachineIncrementArray
public import Autoformalization.ReLUQuadrature.MachineSignificantBits
public import Autoformalization.ReLUQuadrature.MachineEmitBits

/-! Actual control preparation for carry, significant-length scan and canonical numerator emission. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def numeratorCarrySetupInstructions : Program :=
  [.add 4 18 0, .literal 7 2, .add 4 4 7, .copy 19 4, .add 5 16 0]
def numeratorScanSetupInstructions : Program := [.copy 4 19, .copy 5 16]
def numeratorEmitSetupInstructions : Program := [.copy 4 7, .copy 5 16]
def numeratorOutputPrefix : Program :=
  numeratorInitPrefix ++ numeratorCarrySetupInstructions ++ relocateProgram 33 incrementBitsPrefix ++
    numeratorScanSetupInstructions ++ relocateProgram 43 significantBitsPrefix ++
    numeratorEmitSetupInstructions ++ relocateProgram 56 emitBitsPrefix

theorem numeratorOutputPrefix_length : numeratorOutputPrefix.length = 71 := by decide

def numeratorCarrySetupCost (s : MachineState) : ℕ :=
  73 + wordLength (s.memory 18) + 2 * wordLength (s.memory 0) +
    wordLength (s.memory 18 + s.memory 0) + wordLength (s.memory 18 + s.memory 0 + 2) +
    wordLength (s.memory 16)
def numeratorCarrySetupResult (s : MachineState) : MachineState :=
  { (((s.write 4 (s.memory 18 + s.memory 0 + 2)).write 7 2).write 19
      (s.memory 18 + s.memory 0 + 2)).write 5 (s.memory 16 + s.memory 0) with
    pc := 5
    elapsed := s.elapsed + numeratorCarrySetupCost s
    halted := false }

theorem machineSteps_numeratorCarrySetup (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    machineSteps (numeratorCarrySetupInstructions ++ tail) oracle 5 s = some (numeratorCarrySetupResult s) := by
  simp [machineSteps, machineStep, numeratorCarrySetupInstructions, numeratorCarrySetupResult,
    numeratorCarrySetupCost, hpc, hh, MachineState.write, instructionCost, Instruction.immediates, wordLength]
  constructor
  all_goals first
    | (funext a
       by_cases h4 : a = 4 <;> by_cases h5 : a = 5 <;> by_cases h7 : a = 7 <;>
         by_cases h19 : a = 19 <;> simp_all)
    | omega

def numeratorScanSetupResult (s : MachineState) : MachineState :=
  { (s.write 4 (s.memory 19)).write 5 (s.memory 16) with
    pc := 2
    elapsed := s.elapsed + 25 + wordLength (s.memory 19) + wordLength (s.memory 16)
    halted := false }

theorem machineSteps_numeratorScanSetup (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    machineSteps (numeratorScanSetupInstructions ++ tail) oracle 2 s = some (numeratorScanSetupResult s) := by
  simp [machineSteps, machineStep, numeratorScanSetupInstructions, numeratorScanSetupResult,
    hpc, hh, MachineState.write, instructionCost, Instruction.immediates, wordLength]
  omega

def numeratorEmitSetupResult (s : MachineState) : MachineState :=
  { (s.write 4 (s.memory 7)).write 5 (s.memory 16) with
    pc := 2
    elapsed := s.elapsed + 23 + wordLength (s.memory 7) + wordLength (s.memory 16)
    halted := false }

theorem machineSteps_numeratorEmitSetup (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    machineSteps (numeratorEmitSetupInstructions ++ tail) oracle 2 s = some (numeratorEmitSetupResult s) := by
  simp [machineSteps, machineStep, numeratorEmitSetupInstructions, numeratorEmitSetupResult,
    hpc, hh, MachineState.write, instructionCost, Instruction.immediates, wordLength]
  omega

theorem numeratorCarrySetupCost_le (s : MachineState) (N : ℕ)
    (hlen : s.memory 18 + s.memory 0 + 2 ≤ N) (hbase : s.memory 16 ≤ N) :
    numeratorCarrySetupCost s ≤ 79 * wordLength N := by
  have h1 := wordLength_mono (show s.memory 18 ≤ N by omega)
  have h2 := wordLength_mono (show s.memory 0 ≤ N by omega)
  have h3 := wordLength_mono (show s.memory 18 + s.memory 0 ≤ N by omega)
  have h4 := wordLength_mono hlen
  have h5 := wordLength_mono hbase
  have hw := wordLength_pos N
  unfold numeratorCarrySetupCost
  omega

theorem numeratorCarrySetupResult_memory (s : MachineState) (a : ℕ)
    (ha : a < 4 ∨ 9 < a) (h19 : a ≠ 19) :
    (numeratorCarrySetupResult s).memory a = s.memory a := by
  simp [numeratorCarrySetupResult, MachineState.write, show a ≠ 4 by omega,
    show a ≠ 5 by omega, show a ≠ 7 by omega, h19]

theorem numeratorScanSetupResult_memory (s : MachineState) (a : ℕ) (ha : a < 4 ∨ 9 < a) :
    (numeratorScanSetupResult s).memory a = s.memory a := by
  simp [numeratorScanSetupResult, MachineState.write, show a ≠ 4 by omega, show a ≠ 5 by omega]

theorem numeratorEmitSetupResult_memory (s : MachineState) (a : ℕ) (ha : a < 4 ∨ 9 < a) :
    (numeratorEmitSetupResult s).memory a = s.memory a := by
  simp [numeratorEmitSetupResult, MachineState.write, show a ≠ 4 by omega, show a ≠ 5 by omega]

end Autoformalization.ReLUQuadrature
