module

public import Autoformalization.ReLUQuadrature.NetworkRecords
public import Autoformalization.ReLUQuadrature.NetworkInputSize
import Mathlib.Tactic.Ring

/-! Concrete disjoint compiler buffers after the canonical parameter records. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Positions in the single actual RAM heap; each word table is MSB-first. -/
structure CompilerWorkspace where
  metadata : ℕ
  inputWords : ℕ
  outputWords : ℕ
  terms : ℕ
  accA : ℕ
  accB : ℕ
  negT : ℕ
  negU : ℕ
  negO : ℕ
  mask : ℕ
  sumA : ℕ
  sumB : ℕ
  magnitudeBits : ℕ
  gates : ℕ

/--64 metadata cells, two layer buffers, one term block and eight temporary words. -/
def compilerWorkspace (parameterEnd width B p : ℕ) : CompilerWorkspace :=
  let first := parameterEnd+64
  let terms := first+2*(width*B)
  let acc := terms+(width+1)*B
  { metadata:=parameterEnd
    inputWords:=first
    outputWords:=first+width*B
    terms:=terms
    accA:=acc
    accB:=acc+B
    negT:=acc+2*B
    negU:=acc+3*B
    negO:=acc+4*B
    mask:=acc+5*B
    sumA:=acc+6*B
    sumB:=acc+7*B
    magnitudeBits:=acc+8*B
    gates:=acc+8*B+p+1 }

theorem compilerWorkspace_order (E w B p : ℕ) :
    let a := compilerWorkspace E w B p
    a.metadata+64=a.inputWords ∧
    a.inputWords+w*B=a.outputWords ∧ a.outputWords+w*B=a.terms ∧
    a.terms+(w+1)*B=a.accA ∧ a.accA+B=a.accB ∧ a.accB+B=a.negT ∧
    a.negT+B=a.negU ∧ a.negU+B=a.negO ∧ a.negO+B=a.mask ∧
    a.mask+B=a.sumA ∧ a.sumA+B=a.sumB ∧ a.sumB+B=a.magnitudeBits ∧
    a.magnitudeBits+(p+1)=a.gates := by
  dsimp [compilerWorkspace]
  omega

theorem compilerWorkspace_gates (E w B p : ℕ) :
    (compilerWorkspace E w B p).gates=E+64+3*(w*B)+9*B+p+1 := by
  simp only [compilerWorkspace]
  ring

/-- Every temporary table ends before the append-only gate arena. -/
theorem compilerWorkspace_tables (E w B p : ℕ) :
    let a := compilerWorkspace E w B p
    E≤a.inputWords ∧ a.inputWords+w*B≤a.terms ∧ a.outputWords+w*B≤a.terms ∧
    a.terms+(w+1)*B≤a.accA ∧ a.accA+B≤a.negT ∧ a.accB+B≤a.negT ∧
    a.negT+B≤a.negU ∧ a.negU+B≤a.negO ∧ a.negO+B≤a.mask ∧
    a.mask+B≤a.sumA ∧ a.sumA+B≤a.sumB ∧ a.sumB+B≤a.magnitudeBits ∧
    a.magnitudeBits+p+1≤a.gates := by
  dsimp [compilerWorkspace]
  omega

namespace Network

/-- A full layer of B-bit references is bounded by the source resource scale. -/
theorem maxWidth_mul_B_le_S (Φ : Network) (m : ℕ) :
    Φ.maxWidth*Φ.B m≤Φ.S m := by
  have hw : 0 < Φ.maxWidth := Φ.one_le_maxWidth
  have hsq : Φ.maxWidth≤Φ.maxWidth^2 := by
    simpa only [pow_two] using Nat.le_mul_of_pos_right Φ.maxWidth hw
  have hd := Nat.le_mul_of_pos_left (Φ.maxWidth^2) Φ.depth_pos
  have hp := Nat.le_mul_of_pos_right (Φ.depth*Φ.maxWidth^2) Φ.p.pos
  exact Nat.mul_le_mul_right (Φ.B m) (hsq.trans (hd.trans hp))

def compilerWorkspace (Φ : Network) (m : ℕ) : CompilerWorkspace :=
  ReLUQuadrature.compilerWorkspace (32+Φ.layers.parameterWords.length)
    Φ.maxWidth (Φ.B m) Φ.p

theorem compilerWorkspace_gates_le (Φ : Network) (m : ℕ) :
    (Φ.compilerWorkspace m).gates≤117*Φ.S m := by
  have hparam := Φ.parameterWords_length_le_S m
  have hwb := Φ.maxWidth_mul_B_le_S m
  have hb := Φ.B_le_S m
  have hp := Φ.p_add_wordLength_maxWidth_le_B m
  have hs := Φ.S_pos m
  unfold compilerWorkspace
  rw [ReLUQuadrature.compilerWorkspace_gates]
  omega

/-- Allows the evaluation circuit and the later threshold circuit in one source-linear arena. -/
theorem compilerWorkspace_gateArena_le (Φ : Network) (m G : ℕ) (hG : G≤275*Φ.S m) :
    (Φ.compilerWorkspace m).gates+3*G≤1024*Φ.S m := by
  have h := Φ.compilerWorkspace_gates_le m
  omega

/-- Input, parameter and temporary locations are all genuine heap addresses. -/
theorem compilerWorkspace_heap (Φ : Network) (m : ℕ) :
    32≤(Φ.compilerWorkspace m).metadata ∧
    32≤(Φ.compilerWorkspace m).inputWords ∧
    32≤(Φ.compilerWorkspace m).accA ∧
    32≤(Φ.compilerWorkspace m).magnitudeBits := by
  dsimp [compilerWorkspace,ReLUQuadrature.compilerWorkspace]
  omega

end Network
end Autoformalization.ReLUQuadrature
