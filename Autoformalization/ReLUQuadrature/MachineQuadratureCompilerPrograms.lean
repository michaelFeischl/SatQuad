module

public import Autoformalization.ReLUQuadrature.MachineQuadratureCompilerFinal
public import Autoformalization.ReLUQuadrature.MachineSourceCompilerSteps

/-! Closed source-byte programs for CNF construction, quadrature, and prescribed precision. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def quadratureCNFCompilerProgram : Program :=
  countingSourceCompilerPrefix++relocateProgram 1422 quadratureCNFFinalProgram

def quadratureCompilerProgram : Program :=
  countingSourceCompilerPrefix++relocateProgram 1422 quadratureFinalProgram

def prescribedQuadratureCompilerProgram : Program :=
  prescribedSourceCompilerPrefix++relocateProgram 1475 quadratureFinalProgram

theorem quadratureCNFCompilerProgram_length : quadratureCNFCompilerProgram.length=1765 := by
  simp [quadratureCNFCompilerProgram,countingSourceCompilerPrefix_length,quadratureCNFFinalProgram_length]

theorem quadratureCompilerProgram_length : quadratureCompilerProgram.length=1856 := by
  simp [quadratureCompilerProgram,countingSourceCompilerPrefix_length,quadratureFinalProgram_length]

theorem prescribedQuadratureCompilerProgram_length : prescribedQuadratureCompilerProgram.length=1909 := by
  simp [prescribedQuadratureCompilerProgram,prescribedSourceCompilerPrefix_length,quadratureFinalProgram_length]

end Autoformalization.ReLUQuadrature
