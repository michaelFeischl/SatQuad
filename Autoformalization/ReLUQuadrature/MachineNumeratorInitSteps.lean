module

public import Autoformalization.ReLUQuadrature.MachineReadAnswerBits
public import Autoformalization.ReLUQuadrature.MachineFill
public import Autoformalization.ReLUQuadrature.LittleEndianBits
public import Autoformalization.ReLUQuadrature.MachineBlockExecution

/-! Actual small instruction blocks allocating the count numerator's padded bit array. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def numeratorInitInstructions : Program :=
  [.literal 16 32, .literal 17 33, .literal 6 0, .store 16 6, .copy 5 17]
def numeratorPaddingInstructions : Program :=
  [.copy 18 4, .literal 7 1, .add 4 0 7, .literal 6 0]
def numeratorInitPrefix : Program :=
  numeratorInitInstructions ++ relocateProgram 5 readAnswerBitsPrefix ++
    numeratorPaddingInstructions ++ relocateProgram 22 fillPrefix

theorem numeratorInitPrefix_length : numeratorInitPrefix.length = 28 := by decide

def numeratorInitSetupResult (s : MachineState) : MachineState :=
  { ((((s.write 16 32).write 17 33).write 6 0).write 32 0).write 5 33 with
    pc := 5
    elapsed := s.elapsed + 94
    halted := false }

theorem machineSteps_numeratorInit_setup (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    machineSteps (numeratorInitInstructions ++ tail) oracle 5 s = some (numeratorInitSetupResult s) := by
  simp [machineSteps, machineStep, numeratorInitInstructions, numeratorInitSetupResult, hpc, hh,
    MachineState.write, instructionCost, Instruction.immediates, wordLength]

def numeratorPaddingResult (s : MachineState) : MachineState :=
  { (((s.write 18 (s.memory 4)).write 7 1).write 4 (s.memory 0 + 1)).write 6 0 with
    pc := 4
    elapsed := s.elapsed + 46 + wordLength (s.memory 4) + wordLength (s.memory 0)
    halted := false }

theorem machineSteps_numeratorPadding (tail : Program) (oracle : Oracle) (s : MachineState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    machineSteps (numeratorPaddingInstructions ++ tail) oracle 4 s = some (numeratorPaddingResult s) := by
  simp [machineSteps, machineStep, numeratorPaddingInstructions, numeratorPaddingResult, hpc, hh,
    MachineState.write, instructionCost, Instruction.immediates, wordLength]
  omega

theorem numeratorInitSetupResult_memory (s : MachineState) (a : ℕ)
    (h5 : a ≠ 5) (h6 : a ≠ 6) (h16 : a ≠ 16) (h17 : a ≠ 17) :
    (numeratorInitSetupResult s).memory a = storeWordsMemory s.memory 32 [0] a := by
  simp [numeratorInitSetupResult, MachineState.write, storeWordsMemory, h5, h6, h16, h17]

theorem numeratorPaddingResult_memory (s : MachineState) (a : ℕ)
    (h4 : a ≠ 4) (h6 : a ≠ 6) (h7 : a ≠ 7) (h18 : a ≠ 18) :
    (numeratorPaddingResult s).memory a = s.memory a := by
  simp [numeratorPaddingResult, MachineState.write, h4, h6, h7, h18]

theorem numeratorInit_relocate_entry (s : MachineState) (pc : ℕ) (hpc : s.pc = pc) :
    ({s with pc := 0} : MachineState).relocate pc s.elapsed = s := by
  cases s
  simp_all [MachineState.relocate]

end Autoformalization.ReLUQuadrature
