module

public import Autoformalization.ReLUQuadrature.BitSlicing
public import Autoformalization.ReLUQuadrature.SignedWords

/-! Literal leading-zero padding of the source input word into the network's signed width. -/

public section

namespace Autoformalization.ReLUQuadrature

namespace BooleanCircuit

/-- One false gate supplies all leading zeros; the remaining outputs select unchanged input bits. -/
@[expose] def padZeros (p m : ℕ) : BooleanCircuit m (p + m) where
  wires := m + 1
  chain := GateChain.inputs.append (.fixed false)
  outputs := Fin.addCases (fun _ => Fin.last m) Fin.castSucc

theorem padZeros_gateCount (p m : ℕ) : (padZeros p m).gateCount = 1 := rfl

theorem eval_padZeros_prefix (p m : ℕ) (input : Fin m → Bool) (i : Fin p) :
    (padZeros p m).eval input (i.castAdd m) = false := by
  simp only [eval, padZeros, Fin.addCases_left]
  exact GateChain.eval_append_last .inputs (.fixed false) input

theorem eval_padZeros_suffix (p m : ℕ) (input : Fin m → Bool) (i : Fin m) :
    (padZeros p m).eval input (i.natAdd p) = input i := by
  simp only [eval, padZeros, Fin.addCases_right]
  exact GateChain.eval_append_castSucc .inputs (.fixed false) input i

theorem bitsValue_padZeros (p m : ℕ) (input : Fin m → Bool) :
    bitsValue ((padZeros p m).eval input) = bitsValue input := by
  rw [bitsValue_split]
  simp only [eval_padZeros_prefix, eval_padZeros_suffix]
  simp [bitsValue]

/-- The same literal padding with a client-specified total output width. -/
@[expose] def zeroPad (m B : ℕ) (h : m ≤ B) : BooleanCircuit m B where
  wires := (padZeros (B - m) m).wires
  chain := (padZeros (B - m) m).chain
  outputs := fun i => (padZeros (B - m) m).outputs (Fin.cast (Nat.sub_add_cancel h).symm i)

theorem zeroPad_gateCount (m B : ℕ) (h : m ≤ B) : (zeroPad m B h).gateCount = 1 := rfl

theorem bitsValue_zeroPad (m B : ℕ) (h : m ≤ B) (input : Fin m → Bool) :
    bitsValue ((zeroPad m B h).eval input) = bitsValue input := by
  obtain ⟨p, hp⟩ : ∃ p : ℕ, B = p + m := ⟨B - m, (Nat.sub_add_cancel h).symm⟩
  subst B
  have he : (zeroPad m (p + m) h).eval input = (padZeros p m).eval input := by
    funext i
    simp only [eval, zeroPad, padZeros]
    congr 1
    simp only [Fin.addCases, Fin.val_cast, Nat.add_sub_cancel]
    split_ifs
    · rfl
    · apply Fin.ext
      simp
  rw [he]
  exact bitsValue_padZeros p m input

theorem wordToBitVec_zeroPad (m B : ℕ) (h : m ≤ B) (input : Fin m → Bool) :
    wordToBitVec ((zeroPad m B h).eval input) = BitVec.ofNat B (bitsValue input) := by
  apply BitVec.eq_of_toNat_eq
  rw [wordToBitVec_toNat, bitsValue_zeroPad, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt ((bitsValue_lt_two_pow input).trans_le (Nat.pow_le_pow_right (by decide) h))).symm

theorem zeroPad_eq_signedBits (m B : ℕ) (h : m ≤ B) (input : Fin m → Bool) :
    (zeroPad m B h).eval input = signedBits B (bitsValue input) := by
  apply bitsValue_injective
  rw [← wordToBitVec_toNat, ← wordToBitVec_toNat, wordToBitVec_zeroPad,
    wordToBitVec_signedBits, BitVec.ofInt_natCast]

end BooleanCircuit

namespace Network

theorem input_width_le_B (Φ : Network) (m : ℕ) : m + 2 ≤ Φ.B m := by
  unfold B
  omega

/-- Convert the source primary grid word to the uniform signed circuit width. -/
@[expose] def gridInputCircuit (Φ : Network) (m : ℕ) : BooleanCircuit m (Φ.B m) :=
  BooleanCircuit.zeroPad m (Φ.B m) (by have := Φ.input_width_le_B m; omega)

theorem gridInputCircuit_gateCount (Φ : Network) (m : ℕ) :
    (Φ.gridInputCircuit m).gateCount = 1 := rfl

theorem bitsValue_gridInputCircuit (Φ : Network) (m : ℕ) (input : Fin m → Bool) :
    bitsValue ((Φ.gridInputCircuit m).eval input) = bitsValue input :=
  BooleanCircuit.bitsValue_zeroPad m (Φ.B m) _ input

theorem gridInputCircuit_eq_signedBits (Φ : Network) (m : ℕ) (input : Fin m → Bool) :
    (Φ.gridInputCircuit m).eval input = signedBits (Φ.B m) (bitsValue input) :=
  BooleanCircuit.zeroPad_eq_signedBits m (Φ.B m) _ input

theorem signedValue_gridInputCircuit (Φ : Network) (m : ℕ) (input : Fin m → Bool) :
    signedValue ((Φ.gridInputCircuit m).eval input) = (bitsValue input : ℤ) := by
  rw [gridInputCircuit_eq_signedBits]
  have hB := Φ.input_width_le_B m
  have hle : m ≤ Φ.B m - 1 := by omega
  have hnat := (bitsValue_lt_two_pow input).trans_le (Nat.pow_le_pow_right (by decide) hle)
  apply signedValue_signedBits
  · omega
  · have : 0 ≤ (bitsValue input : ℤ) := Int.natCast_nonneg _
    have : 0 ≤ (2 : ℤ) ^ (Φ.B m - 1) := by positivity
    omega
  · exact_mod_cast hnat

theorem signedValue_gridInputCircuit_encode (Φ : Network) (m : ℕ) (j : Fin (2 ^ m)) :
    signedValue ((Φ.gridInputCircuit m).eval ((bitsEquivFin m).symm j)) = (j.val : ℤ) := by
  rw [signedValue_gridInputCircuit, bitsValue_bitsEquivFin_symm]

end Network

end Autoformalization.ReLUQuadrature
