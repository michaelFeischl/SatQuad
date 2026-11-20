module

public import Autoformalization.ReLUQuadrature.MachineCompilerStart
public import Autoformalization.ReLUQuadrature.MachineCountingCompilerStart
public import Autoformalization.ReLUQuadrature.MachinePrescribedCompilerStart
public import Autoformalization.ReLUQuadrature.MachineNetworkLayersSteps

/-! Fixed source-byte compiler prefixes, including actual input initialization and complete traversal. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def sourceCompilerPrefix : Program := compilerStartPrefix++relocateProgram 187 networkLayersPrefix

def countingSourceCompilerPrefix : Program := countingCompilerStartPrefix++relocateProgram 188 networkLayersPrefix

def prescribedSourceCompilerPrefix : Program := prescribedCompilerStartPrefix++relocateProgram 241 networkLayersPrefix

theorem sourceCompilerPrefix_length : sourceCompilerPrefix.length=1421 := by
  simp [sourceCompilerPrefix,compilerStartPrefix_length,networkLayersPrefix_length]

theorem countingSourceCompilerPrefix_length : countingSourceCompilerPrefix.length=1422 := by
  simp [countingSourceCompilerPrefix,countingCompilerStartPrefix_length,networkLayersPrefix_length]

theorem prescribedSourceCompilerPrefix_length : prescribedSourceCompilerPrefix.length=1475 := by
  simp [prescribedSourceCompilerPrefix,prescribedCompilerStartPrefix_length,networkLayersPrefix_length]

end Autoformalization.ReLUQuadrature
