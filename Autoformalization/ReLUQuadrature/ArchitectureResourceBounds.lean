module

public import Autoformalization.ReLUQuadrature.PrecisionResourceBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Source absorption of the actual architecture-product scan's word-length work. -/

public section
namespace Autoformalization.ReLUQuadrature.Network

theorem depth_le_B (Φ : Network) (m : ℕ) : Φ.depth≤Φ.B m := by
  have h := Nat.le_mul_of_pos_right Φ.depth
    (show 0<(Φ.p : ℕ)+Nat.clog 2 (Φ.maxWidth+1) by have hp := Φ.p.pos; omega)
  unfold B
  omega

/-- Binary address lengths stay small enough after multiplication by actual network depth. -/
theorem depth_mul_address_wordLength_le (Φ : Network) (m : ℕ) :
    Φ.depth*wordLength (64*Φ.S m)≤8*Φ.S m := by
  let K := Φ.maxWidth^2*(Φ.p : ℕ)*Φ.B m
  have hfactor : 0<Φ.maxWidth^2*(Φ.p : ℕ) := Nat.mul_pos (pow_pos Φ.one_le_maxWidth _) Φ.p.pos
  have hBK : Φ.B m≤K := Nat.le_mul_of_pos_left _ hfactor
  have hLK := (Φ.depth_le_B m).trans hBK
  have hK : 0<K := (Φ.B_pos m).trans_le hBK
  have hS : Φ.S m=Φ.depth*K := by dsimp [K,S]; ring
  have hscale : Φ.S m≤K^2 := by rw [hS,pow_two]; exact Nat.mul_le_mul_right K hLK
  have hkpow := K.lt_two_pow_self
  have hsquare : K^2<(2^K)^2 := by nlinarith
  have hpow : 64*Φ.S m<2^(8*K) := by
    calc
      64*Φ.S m≤64*K^2 := Nat.mul_le_mul_left 64 hscale
      _ < 64*(2^K)^2 := Nat.mul_lt_mul_of_pos_left hsquare (by decide)
      _ = 2^(K*2+6) := by rw [pow_add,pow_mul]; norm_num; ring
      _ ≤ 2^(8*K) := Nat.pow_le_pow_right (by decide) (by omega)
  have hx : 64*Φ.S m≠0 := by have hs := Φ.S_pos m; omega
  have hl := (Nat.log2_lt hx).mpr hpow
  have hw : wordLength (64*Φ.S m)≤8*K := by unfold wordLength; omega
  have h := Nat.mul_le_mul_left Φ.depth hw
  calc
    _ ≤ Φ.depth*(8*K) := h
    _ = 8*Φ.S m := by rw [hS]; ring

/-- R itself may be large; the depth-weighted actual bit length fits S. -/
theorem depth_mul_R_wordLength_le (Φ : Network) (m : ℕ) :
    Φ.depth*wordLength Φ.R≤Φ.S m := by
  have hfactor : 0<Φ.maxWidth^2*(Φ.p : ℕ) := Nat.mul_pos (pow_pos Φ.one_le_maxWidth _) Φ.p.pos
  have h := (Φ.R_wordLength_le_B m).trans (Nat.le_mul_of_pos_left (Φ.B m) hfactor)
  have hprod := Nat.mul_le_mul_left Φ.depth h
  simpa only [S,Nat.mul_assoc] using hprod

/-- The literal architecture scanner's staged loop bound is source-linear times address length. -/
theorem architecture_loop_cost_le (Φ : Network) (m : ℕ) :
    10000*(Φ.depth-1)*(wordLength (64*Φ.S m)+1)*
      (wordLength (64*Φ.S m)+wordLength Φ.R+1)≤
      200000*Φ.S m*wordLength (64*Φ.S m) := by
  let W := wordLength (64*Φ.S m)
  have hW : 0<W := wordLength_pos _
  have h1 := Φ.depth_mul_address_wordLength_le m
  have h2 := Φ.depth_mul_R_wordLength_le m
  have h3 : Φ.depth≤Φ.S m := (Φ.depth_le_B m).trans (Φ.B_le_S m)
  have hsum : Φ.depth*(W+wordLength Φ.R+1)≤10*Φ.S m := by
    dsimp [W]
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega
  have hbase : (Φ.depth-1)*(W+wordLength Φ.R+1)≤10*Φ.S m :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans hsum
  have hprod := Nat.mul_le_mul hbase (show W+1≤2*W by omega)
  change 10000*(Φ.depth-1)*(W+1)*(W+wordLength Φ.R+1)≤200000*Φ.S m*W
  nlinarith only [hprod]

end Autoformalization.ReLUQuadrature.Network
