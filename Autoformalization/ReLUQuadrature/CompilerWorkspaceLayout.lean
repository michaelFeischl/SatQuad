module

public import Autoformalization.ReLUQuadrature.CompilerWorkspace

/-! Disjoint physical compiler buffers for every source layer of bounded width. -/

public section
namespace Autoformalization.ReLUQuadrature

/-- The shared workspace realizes every affine-layer separation using only the two source width bounds. -/
theorem compilerWorkspace_affine_layout (E w B p n d : ℕ) (hn : n ≤ w) (hd : d ≤ w) :
    let a := compilerWorkspace E w B p
    a.metadata+64 ≤ a.inputWords ∧
    a.inputWords+n*B ≤ a.outputWords ∧
    a.outputWords+d*B ≤ a.terms ∧
    a.terms+(n+1)*B ≤ a.accA ∧
    a.accA+B ≤ a.accB ∧ a.accB+B ≤ a.negT ∧
    a.negT+B ≤ a.negU ∧ a.negU+2*B ≤ a.sumA ∧
    a.sumA+B ≤ a.sumB ∧ a.sumB+B ≤ a.magnitudeBits ∧
    a.magnitudeBits+(p+1)=a.gates := by
  have hnB := Nat.mul_le_mul_right B hn
  have hdB := Nat.mul_le_mul_right B hd
  dsimp [compilerWorkspace]
  simp only [Nat.add_mul,Nat.one_mul]
  omega

/-- Whole-layer ReLU consumes the completed output table and writes the next input table. -/
theorem compilerWorkspace_relu_layout (E w B p d : ℕ) (hd : d ≤ w) :
    let a := compilerWorkspace E w B p
    a.metadata+64 ≤ a.inputWords ∧
    a.inputWords+d*B ≤ a.outputWords ∧
    a.outputWords+d*B ≤ a.mask ∧
    a.mask+B ≤ a.gates := by
  have hdB := Nat.mul_le_mul_right B hd
  dsimp [compilerWorkspace]
  simp only [Nat.add_mul,Nat.one_mul]
  omega

end Autoformalization.ReLUQuadrature
