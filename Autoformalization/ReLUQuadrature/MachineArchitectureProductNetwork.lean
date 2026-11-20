module

public import Autoformalization.ReLUQuadrature.MachineArchitectureProduct
public import Autoformalization.ReLUQuadrature.ArchitectureResourceBounds
public import Autoformalization.ReLUQuadrature.MachineComputeWidthNetwork
import Mathlib.Tactic.Linarith

/-! Discharge the architecture scanner's address and bit-complexity caps from the source network. -/

public section
namespace Autoformalization.ReLUQuadrature

/-- Every actual source header fits the analysis budget; R remains charged at its true bit length. -/
theorem machineSteps_architecture_product_network (tail : Program) (oracle : Oracle)
    (s : MachineState) (Φ : Network) (m : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (hptr : s.memory 5=32)
    (hheaders : ∀ i : Fin 4, s.memory i.val≤Φ.S m)
    (hram : ∀ i : Fin Φ.layers.parameterWords.length,
      s.memory (32+i.val)=Φ.layers.parameterWords[i.val]) :
    ∃ steps result,
      steps≤150*Φ.S m ∧
      machineSteps (architectureProductPrefix++tail) oracle steps s=some result ∧
      ArchitectureProductPost s result Φ.layers ∧
      result.elapsed≤s.elapsed+201000*Φ.S m*wordLength (64*Φ.S m) := by
  let S := Φ.S m
  let W := wordLength (64*S)
  have hS : 0<S := Φ.S_pos m
  have hW : 0<W := wordLength_pos _
  have hlen := Φ.parameterWords_length_le_S m
  have hwidth := Φ.maxWidth_le_S m
  obtain ⟨steps,r,hs,hr,post,hcost⟩ := machineSteps_architecture_product Φ.layers tail oracle s (64*S)
    hp hh (by rw [hptr])
    (by rw [hptr]; change Φ.layers.parameterWords.length≤7*S at hlen; omega)
    (by change Φ.maxWidth+1≤64*S; change Φ.maxWidth≤S at hwidth; omega)
    (by simpa only [hptr] using hram)
  have hL : Φ.depth≤S := Φ.depth_le_S m
  have hLW : Φ.depth*W≤8*S := Φ.depth_mul_address_wordLength_le m
  have hs' : steps≤12+(22+14*W)*Φ.depth := by
    change steps≤12+(22+14*W)*(Φ.depth-1) at hs
    exact hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
  have hw (i : Fin 4) : wordLength (s.memory i.val)≤W :=
    wordLength_mono ((hheaders i).trans (show S≤64*S by omega))
  have hw0 := hw ⟨0,by decide⟩
  have hw1 := hw ⟨1,by decide⟩
  have hw2 := hw ⟨2,by decide⟩
  have hw3 := hw ⟨3,by decide⟩
  have hloop := Φ.architecture_loop_cost_le m
  have hWS := Nat.le_mul_of_pos_left W hS
  have hSW : 0<S*W := Nat.mul_pos hS hW
  refine ⟨steps,r,?_,hr,post,?_⟩
  · change steps≤150*S
    nlinarith only [hs',hLW,hL,hS]
  · change r.elapsed≤s.elapsed+201000*S*W
    change r.elapsed≤s.elapsed+193+W+
      2*(wordLength (s.memory 0)+wordLength (s.memory 1)+wordLength (s.memory 2)+wordLength (s.memory 3))+
      10000*(Φ.depth-1)*(W+1)*(W+wordLength Φ.R+1) at hcost
    change 10000*(Φ.depth-1)*(W+1)*(W+wordLength Φ.R+1)≤200000*S*W at hloop
    nlinarith only [hcost,hloop,hw0,hw1,hw2,hw3,hWS,hSW]

end Autoformalization.ReLUQuadrature
