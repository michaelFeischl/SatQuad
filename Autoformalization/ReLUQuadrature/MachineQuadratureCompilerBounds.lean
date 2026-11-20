module

public import Autoformalization.ReLUQuadrature.CompilerWorkspaceLayout
public import Autoformalization.ReLUQuadrature.MathematicalConstruction
public import Autoformalization.ReLUQuadrature.MachineThresholdBackend

/-! Source-derived allocation and gate capacities for the final quadrature compiler phases. -/

public section
namespace Autoformalization.ReLUQuadrature.Network

theorem evaluationCircuit_gateCount_eq (Φ : Network) (m k : ℕ) (hk : k≤m) :
    (Φ.evaluationCircuit m k hk).gateCount=(Φ.numeratorCircuit m).gateCount := by
  rw [evaluationCircuit,BooleanCircuit.compose_gateCount,BooleanCircuit.slice_gateCount,Nat.add_zero]

theorem quadratureCompiler_gateCount_le (Φ : Network) (m k : ℕ) (hk : k≤m) :
    (Φ.evaluationCircuit m k hk).thresholdCircuit.gateCount≤275*Φ.S m := by
  have hg := Φ.evaluationCircuit_gateCount_le m k hk
  have hm := Φ.m_le_S m
  have hs := Φ.S_pos m
  rw [BooleanCircuit.thresholdCircuit_gateCount]
  omega

theorem quadratureCompiler_layout (Φ : Network) (m k : ℕ) (hk : k≤m) :
    let a := Φ.compilerWorkspace m
    let R := a.outputWords+(Φ.B m-(m+Φ.depth*Φ.f.val))
    32≤a.metadata ∧ a.metadata+21≤a.inputWords ∧ a.inputWords+k≤a.gates ∧
      a.inputWords+k≤R ∧ R+k≤a.gates ∧ 32≤a.outputWords ∧
      a.metadata+20≤1024*Φ.S m ∧ a.outputWords+Φ.B m≤1024*Φ.S m := by
  let a := Φ.compilerWorkspace m
  have horder := compilerWorkspace_order (32+Φ.layers.parameterWords.length) Φ.maxWidth (Φ.B m) Φ.p
  change a.metadata+64=a.inputWords ∧ a.inputWords+Φ.maxWidth*Φ.B m=a.outputWords ∧
    a.outputWords+Φ.maxWidth*Φ.B m=a.terms ∧ a.terms+(Φ.maxWidth+1)*Φ.B m=a.accA ∧
    a.accA+Φ.B m=a.accB ∧ a.accB+Φ.B m=a.negT ∧ a.negT+Φ.B m=a.negU ∧
    a.negU+Φ.B m=a.negO ∧ a.negO+Φ.B m=a.mask ∧ a.mask+Φ.B m=a.sumA ∧
    a.sumA+Φ.B m=a.sumB ∧ a.sumB+Φ.B m=a.magnitudeBits ∧ a.magnitudeBits+(Φ.p+1)=a.gates at horder
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := horder
  have hE := (Φ.compilerWorkspace_heap m).1
  have hG := Φ.compilerWorkspace_gates_le m
  have hB := Nat.le_mul_of_pos_left (Φ.B m) Φ.one_le_maxWidth
  have hm := Φ.input_width_le_B m
  have hq := Φ.output_exponent_le_B m
  change 32≤a.metadata at hE
  change a.gates≤117*Φ.S m at hG
  change 32≤a.metadata ∧ a.metadata+21≤a.inputWords ∧ a.inputWords+k≤a.gates ∧
    a.inputWords+k≤a.outputWords+(Φ.B m-(m+Φ.depth*Φ.f.val)) ∧
    a.outputWords+(Φ.B m-(m+Φ.depth*Φ.f.val))+k≤a.gates ∧ 32≤a.outputWords ∧
    a.metadata+20≤1024*Φ.S m ∧ a.outputWords+Φ.B m≤1024*Φ.S m
  omega

theorem quadratureCompiler_caps (Φ : Network) (m k : ℕ) (hk : k≤m) :
    (Φ.compilerWorkspace m).gates+(Φ.evaluationCircuit m k hk).thresholdCircuit.chain.ramWords.length≤
        1024*Φ.S m ∧
      (Φ.evaluationCircuit m k hk).thresholdCircuit.wires+2≤1024*Φ.S m := by
  have hg := Φ.quadratureCompiler_gateCount_le m k hk
  have hheap := Φ.compilerWorkspace_gateArena_le m _ hg
  have hw : (Φ.evaluationCircuit m k hk).thresholdCircuit.wires=
      (m+k)+(Φ.evaluationCircuit m k hk).thresholdCircuit.gateCount :=
    (Φ.evaluationCircuit m k hk).thresholdCircuit.chain.wireCount_eq
  have hm := Φ.m_le_S m
  have hs := Φ.S_pos m
  rw [GateChain.ramWords_length]
  exact ⟨hheap,by omega⟩

end Autoformalization.ReLUQuadrature.Network
