module

public import Autoformalization.ReLUQuadrature.MachineThresholdCompile
public import Autoformalization.ReLUQuadrature.MachineAcceptingCNFOutput
public import Autoformalization.ReLUQuadrature.MachineCountingBackend
public import Autoformalization.ReLUQuadrature.MachineHalt

/-! Fixed threshold-to-CNF and threshold-to-counting programs, with actual final halting. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def thresholdCNFBeforeHalt : Program :=
  thresholdCompilePrefix++relocateProgram 250 acceptingCNFOutputPrefix

def thresholdCNFProgram : Program := thresholdCNFBeforeHalt++[.halt]

def thresholdCountingProgram : Program :=
  thresholdCompilePrefix++relocateProgram 250 countingBackendProgram

theorem thresholdCNFBeforeHalt_length : thresholdCNFBeforeHalt.length=333 := by
  simp [thresholdCNFBeforeHalt,thresholdCompilePrefix_length,acceptingCNFOutputPrefix_length]

theorem thresholdCNFProgram_length : thresholdCNFProgram.length=334 := by
  simp [thresholdCNFProgram,thresholdCNFBeforeHalt_length]

theorem thresholdCountingProgram_length : thresholdCountingProgram.length=425 := by
  simp [thresholdCountingProgram,thresholdCompilePrefix_length,countingBackendProgram_length]

theorem BooleanCircuit.thresholdCircuit_ramWords_length {m k : ℕ} (c : BooleanCircuit m k) :
    c.thresholdCircuit.chain.ramWords.length=3*c.gateCount+3+51*k := by
  rw [thresholdCircuit_ramWords,List.length_append,GateChain.ramWords_length,comparatorWords_length]
  have h := thresholdLifted_gateCount c
  change c.thresholdLifted.gateCount=c.gateCount at h
  change 3*c.thresholdLifted.gateCount+(3+51*k)=_
  rw [h]
  omega

end Autoformalization.ReLUQuadrature
