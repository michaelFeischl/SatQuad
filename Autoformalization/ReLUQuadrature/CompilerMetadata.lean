module

public import Autoformalization.ReLUQuadrature.MachineWorkspaceAllocation

/-! The literal source-valued metadata and observations produced by input initialization and allocation. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- The eight source headers followed by the thirteen actual workspace addresses. -/
def Network.compilerMetadataWords (Φ : Network) (m k : ℕ) : List ℕ :=
  [m,k,Φ.p,Φ.f.val,Φ.B m,Φ.maxWidth,Φ.depth,32]++compilerAddressWords (Φ.compilerWorkspace m)

theorem Network.compilerMetadataWords_length (Φ : Network) (m k : ℕ) :
    (Φ.compilerMetadataWords m k).length=21 := rfl

/-- Observations of the actual initialized compiler state, used only as a proved output. -/
structure CompilerWorkspacePost (Φ : Network) (m k pc : ℕ) (s : MachineState) : Prop where
  pc_eq : s.pc=pc
  halted_eq : s.halted=false
  m_eq : s.memory 0=m
  k_eq : s.memory 1=k
  p_eq : s.memory 2=Φ.p
  f_eq : s.memory 3=Φ.f.val
  depth_eq : s.memory 13=Φ.depth
  maxWidth_eq : s.memory 14=Φ.maxWidth
  width_eq : s.memory 20=Φ.B m
  input_pointer_eq : s.memory 5=(Φ.compilerWorkspace m).inputWords
  wire_eq : s.memory 8=m
  gate_pointer_eq : s.memory 12=(Φ.compilerWorkspace m).gates
  cursor_eq : s.memory 21=(Φ.compilerWorkspace m).metadata+21
  accumulator_eq : s.memory 23=(Φ.compilerWorkspace m).accA
  magnitude_eq : s.memory 30=(Φ.compilerWorkspace m).magnitudeBits
  metadata_base_eq : s.memory 31=(Φ.compilerWorkspace m).metadata
  metadata_eq : ∀ i : Fin 21, s.memory ((Φ.compilerWorkspace m).metadata+i.val)=
    (Φ.compilerMetadataWords m k)[i.val]'(by rw [Φ.compilerMetadataWords_length]; exact i.isLt)
  parameters_eq : ∀ i : Fin Φ.layers.parameterWords.length,
    s.memory (32+i.val)=Φ.layers.parameterWords[i.val]
  input_eq : s.input=[]
  answer_eq : s.answer=[]
  output_eq : s.outputRev=[]
  query_eq : s.queryRev=[]
  history_eq : s.queriesRev=[]

end Autoformalization.ReLUQuadrature
