module

public import Autoformalization.ReLUQuadrature.MachineComputeWidth
public import Autoformalization.ReLUQuadrature.MachineHeader

import Mathlib.Tactic.Linarith

/-! Discharge metadata arithmetic caps from the actual source network resource scale. -/

public section
namespace Autoformalization.ReLUQuadrature
namespace Network

theorem depth_le_S (Φ : Network) (m : ℕ) : Φ.depth ≤ Φ.S m := by
  have hw : 0 < Φ.maxWidth^2 := pow_pos Φ.one_le_maxWidth 2
  have hp := Φ.p.pos
  have hb := Φ.B_pos m
  have h := Nat.le_mul_of_pos_right Φ.depth (Nat.mul_pos (Nat.mul_pos hw hp) hb)
  simpa only [S, Nat.mul_assoc] using h

theorem maxWidth_le_S (Φ : Network) (m : ℕ) : Φ.maxWidth ≤ Φ.S m := by
  have hw : Φ.maxWidth ≤ Φ.maxWidth^2 := by
    simpa only [pow_two] using Nat.le_mul_of_pos_right Φ.maxWidth Φ.one_le_maxWidth
  have h1 := Nat.le_mul_of_pos_left (Φ.maxWidth^2) Φ.depth_pos
  have h2 := Nat.le_mul_of_pos_right (Φ.depth*Φ.maxWidth^2) Φ.p.pos
  have h3 := Nat.le_mul_of_pos_right (Φ.depth*Φ.maxWidth^2*(Φ.p : ℕ)) (Φ.B_pos m)
  exact hw.trans (h1.trans (h2.trans h3))

theorem p_clog_le_S (Φ : Network) (m : ℕ) :
    (Φ.p : ℕ)+Nat.clog 2 (Φ.maxWidth+1) ≤ Φ.S m := by
  have h := Nat.le_mul_of_pos_left ((Φ.p : ℕ)+Nat.clog 2 (Φ.maxWidth+1)) Φ.depth_pos
  have hb := Φ.B_le_S m
  unfold B at hb
  omega

end Network

/-- Ordinary bit-length arithmetic is absorbed by the positive source scale. -/
theorem wordLength_sq_le_two_scale (S : ℕ) (hS : 0 < S) :
    wordLength S ^ 2 ≤ 2*S*wordLength S := by
  have h : wordLength S ≤ 2*S := by
    have hl := Nat.log2_le_self S
    unfold wordLength
    omega
  have hm := Nat.mul_le_mul_right (wordLength S) h
  simpa only [pow_two] using hm

/-- Actual metadata computation with all six operand caps discharged by the source fields.
The displayed register equalities are caller-state observations, not additional source premises. -/
theorem machineSteps_computeWidth_network (tail : Program) (oracle : Oracle)
    (Φ : Network) (m k : ℕ) (hk : k ≤ m) (frame : MachineState)
    (hm : frame.memory 0=m) (hkreg : frame.memory 1=k) (hp : frame.memory 2=Φ.p)
    (hf : frame.memory 3=Φ.f.val) (hL : frame.memory 13=Φ.depth)
    (hw : frame.memory 14=Φ.maxWidth) :
    ∃ result,
      machineSteps (computeWidthPrefix ++ tail) oracle (computeWidthFuel frame)
        (computeWidthEntry frame) = some result ∧
      result.pc = 29 ∧ result.halted = false ∧ result.memory 20=Φ.B m ∧
      (∀ a, a < 4 ∨ (6 < a ∧ (a < 16 ∨ 20 < a)) → result.memory a=frame.memory a) ∧
      result.input=frame.input ∧ result.answer=frame.answer ∧ result.outputRev=frame.outputRev ∧
      result.queryRev=frame.queryRev ∧ result.queriesRev=frame.queriesRev ∧
      result.elapsed ≤ frame.elapsed+6000*Φ.S m*wordLength (Φ.S m) := by
  have hlog : computeWidthLog frame=Nat.clog 2 (Φ.maxWidth+1) := by simp [computeWidthLog,hw]
  have hbudget : frame.memory 0+2+frame.memory 13*(frame.memory 2+computeWidthLog frame)=Φ.B m := by
    simp [hm,hL,hp,hlog,Network.B]
  obtain ⟨result,hrun,hpc,hhalt,hout,hmem,hin,hans,houtbuf,hquery,hhistory,htime⟩ :=
    machineSteps_computeWidth_spec tail oracle frame (Φ.S m)
      (by simpa only [hkreg] using hk.trans (Φ.m_le_S m))
      (by rw [hf]; exact (Nat.le_of_lt_succ Φ.f.isLt).trans (Φ.p_le_S m))
      (by simpa only [hL] using Φ.depth_le_S m)
      (by simpa only [hw] using Φ.maxWidth_le_S m)
      (by simpa only [hp,hlog] using Φ.p_clog_le_S m)
      (by simpa only [hbudget] using Φ.B_le_S m)
  refine ⟨result,hrun,hpc,hhalt,hout.trans hbudget,hmem,hin,hans,houtbuf,hquery,hhistory,?_⟩
  have hs := wordLength_sq_le_two_scale (Φ.S m) (Φ.S_pos m)
  nlinarith only [htime, hs]

end Autoformalization.ReLUQuadrature
