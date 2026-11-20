module

public import Autoformalization.ReLUQuadrature.MachineClog
public import Autoformalization.ReLUQuadrature.MachineHeader

import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Size

/-! Linear source-input size, including every literal list and hidden-width prefix. -/

public section

namespace Autoformalization.ReLUQuadrature

/-- Inclusive source magnitude bounds also cover the endpoint magnitude 2^p. -/
theorem Coefficient.encodeInt_length_le {p : ℕ+} (a : Coefficient p) :
    (encodeInt a.val).length ≤ 6 * (p : ℕ) := by
  have ha : a.val.natAbs ≤ 2 ^ (p : ℕ) := by
    have h : (a.val.natAbs : ℤ) ≤ (2 : ℤ) ^ (p : ℕ) := by
      simpa only [Int.natCast_natAbs] using a.property
    exact_mod_cast h
  have hb : a.val.natAbs.bits.length ≤ (p : ℕ) + 1 := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_size ha).trans_eq Nat.size_pow
  have hp := p.pos
  simp only [encodeInt, List.length_append, List.length_cons, List.length_nil, encodeNat_length]
  omega

namespace Layer

/-- Includes both dimension fields, the matrix list length, every row length, and the bias-list length. -/
theorem encode_length_le {p n m : ℕ+} (A : Layer p n m) (W : ℕ)
    (hn : (n : ℕ) ≤ W) (hm : (m : ℕ) ≤ W) :
    A.encode.length ≤ 27 * (W ^ 2 * ((p : ℕ) + wordLength W)) := by
  let c := (p : ℕ) + wordLength W
  have hp : (p : ℕ) ≤ c := Nat.le_add_right _ _
  have hw : wordLength W ≤ c := Nat.le_add_left _ _
  have henc (v : ℕ) (hv : v ≤ W) : (encodeNat v).length ≤ 3 * c :=
    (encodeNat_length_le_of_le hv).trans (Nat.mul_le_mul_left 3 hw)
  have hcoef (a : Coefficient p) : (encodeInt a.val).length ≤ 6 * c :=
    a.encodeInt_length_le.trans (Nat.mul_le_mul_left 6 hp)
  have hrow (i : Fin (m : ℕ)) :
      (encodeList encodeInt (List.ofFn fun j : Fin (n : ℕ) => (A.weight i j).val)).length ≤
        3 * c + (n : ℕ) * (6 * c) := by
    have h := encodeList_length_le encodeInt
      (List.ofFn fun j : Fin (n : ℕ) => (A.weight i j).val) (6 * c) (by
        intro z hz
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
        exact hcoef (A.weight i j))
    rw [List.length_ofFn] at h
    exact h.trans (Nat.add_le_add_right (henc n hn) _)
  have hmatrix := encodeList_length_le (encodeList encodeInt)
    (List.ofFn fun i : Fin (m : ℕ) => List.ofFn fun j : Fin (n : ℕ) => (A.weight i j).val)
    (3 * c + (n : ℕ) * (6 * c)) (by
      intro row hrowmem
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrowmem
      exact hrow i)
  rw [List.length_ofFn] at hmatrix
  have hbias := encodeList_length_le encodeInt
    (List.ofFn fun i : Fin (m : ℕ) => (A.bias i).val) (6 * c) (by
      intro z hz
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      exact hcoef (A.bias i))
  rw [List.length_ofFn] at hbias
  have hraw : A.encode.length ≤ (12 + 9 * (m : ℕ) + 6 * ((m : ℕ) * (n : ℕ))) * c := by
    simp only [encode, List.length_append]
    have hncode := henc n hn
    have hmcode := henc m hm
    calc
      _ ≤ 3*c + 3*c + (3*c + (m : ℕ)*(3*c + (n : ℕ)*(6*c))) +
          (3*c + (m : ℕ)*(6*c)) := by omega
      _ = _ := by ring
  have hWpos : 0 < W := n.pos.trans_le hn
  have hWsq : 1 ≤ W ^ 2 := Nat.one_le_pow _ _ hWpos
  have hmWsq : (m : ℕ) ≤ W ^ 2 := hm.trans (by
    simpa only [pow_two] using Nat.le_mul_of_pos_right W hWpos)
  have hmn : (m : ℕ) * (n : ℕ) ≤ W ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hm hn
  have hfactor : 12 + 9 * (m : ℕ) + 6 * ((m : ℕ) * (n : ℕ)) ≤ 27 * W ^ 2 := by omega
  exact hraw.trans ((Nat.mul_le_mul_right c hfactor).trans_eq (by simp only [Nat.mul_assoc, c]))

end Layer

namespace Layers

/-- Includes each layer-kind bit and the additional hidden-width field in the frozen codec. -/
theorem encode_length_le {p n : ℕ+} (N : Layers p n) (W : ℕ) (hW : N.maxWidth ≤ W) :
    N.encode.length ≤ 32 * N.depth * (W ^ 2 * ((p : ℕ) + wordLength W)) := by
  let c := (p : ℕ) + wordLength W
  let M := W ^ 2 * c
  have hWpos : 0 < W := N.one_le_maxWidth.trans hW
  have hcpos : 0 < c := lt_of_lt_of_le p.pos (Nat.le_add_right _ _)
  have hcM : c ≤ M := Nat.le_mul_of_pos_left _ (pow_pos hWpos _)
  have hMpos : 0 < M := Nat.mul_pos (pow_pos hWpos _) hcpos
  change N.encode.length ≤ 32 * N.depth * M
  induction N with
  | output A =>
    have hn := (Layers.output A).inputWidth_le_maxWidth.trans hW
    have hm := (Layers.output A).one_le_maxWidth.trans hW
    have ha : A.encode.length ≤ 27 * M := A.encode_length_le W hn hm
    simp only [encode, List.length_append, List.length_cons, List.length_nil, depth, Nat.mul_one]
    omega
  | @hidden n width A tail ih =>
    have hn := (Layers.hidden width A tail).inputWidth_le_maxWidth.trans hW
    have hw := (hiddenWidth_le_maxWidth width A tail).trans hW
    have ht := (tail_maxWidth_le width A tail).trans hW
    have ha : A.encode.length ≤ 27 * M := A.encode_length_le W hn hw
    have hh := ih ht
    have hwidth : (encodeNat (width : ℕ)).length ≤ 3 * c :=
      (encodeNat_length_le_of_le hw).trans (Nat.mul_le_mul_left 3 (Nat.le_add_left _ _))
    simp only [encode, List.length_append, List.length_cons, List.length_nil, depth,
      Nat.mul_add, Nat.mul_one, Nat.add_mul]
    omega

end Layers

namespace Network

/-- The source bitwidth budget absorbs both parameter precision and dimension-word length. -/
theorem p_add_wordLength_maxWidth_le_B (Φ : Network) (m : ℕ) :
    (Φ.p : ℕ) + wordLength Φ.maxWidth ≤ Φ.B m := by
  have hw := wordLength_le_bits_length_add_one Φ.maxWidth
  rw [← clog_succ_eq_bits_length] at hw
  have hd := Nat.le_mul_of_pos_left
    ((Φ.p : ℕ) + Nat.clog 2 (Φ.maxWidth + 1)) Φ.depth_pos
  unfold B
  omega

/-- The full raw layer encoding, not its compact RAM representation, is linear in S. -/
theorem layers_encode_length_le_S (Φ : Network) (m : ℕ) :
    Φ.layers.encode.length ≤ 32 * Φ.S m := by
  have h := Φ.layers.encode_length_le Φ.maxWidth le_rfl
  change Φ.layers.encode.length ≤
    32 * Φ.depth * (Φ.maxWidth ^ 2 * ((Φ.p : ℕ) + wordLength Φ.maxWidth)) at h
  have hc := Nat.mul_le_mul_left (32 * Φ.depth * Φ.maxWidth ^ 2)
    (Φ.p_add_wordLength_maxWidth_le_B m)
  have hp := Nat.le_mul_of_pos_right (Φ.depth * Φ.maxWidth ^ 2) Φ.p.pos
  have hb := Nat.mul_le_mul_right (Φ.B m) hp
  have hs : Φ.depth * Φ.maxWidth ^ 2 * Φ.B m ≤ Φ.S m := hb
  calc
    _ ≤ 32 * Φ.depth * (Φ.maxWidth ^ 2 * ((Φ.p : ℕ) + wordLength Φ.maxWidth)) := h
    _ ≤ 32 * (Φ.depth * Φ.maxWidth ^ 2 * Φ.B m) := by
      simpa only [Nat.mul_assoc] using hc
    _ ≤ 32 * Φ.S m := Nat.mul_le_mul_left 32 hs

end Network

/-- A canonical natural field bounded by a positive cap has at most three cap-many bits. -/
theorem encodeNat_length_le_three_cap {n N : ℕ} (hn : n ≤ N) (hN : 0 < N) :
    (encodeNat n).length ≤ 3 * N := by
  have hb : n.bits.length ≤ n := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr n.lt_two_pow_self
  rw [encodeNat_length]
  omega

/-- Literal complete input size, with all four problem headers and every network-code prefix included. -/
theorem problemEncoding_length_le (Φ : Network) (m k : ℕ) (hk : k ≤ m) :
    (problemEncoding Φ m k).length ≤ 44 * Φ.S m := by
  have hS := Φ.S_pos m
  have hm := encodeNat_length_le_three_cap (Φ.m_le_S m) hS
  have hkc := encodeNat_length_le_three_cap (hk.trans (Φ.m_le_S m)) hS
  have hp := encodeNat_length_le_three_cap (Φ.p_le_S m) hS
  have hf := encodeNat_length_le_three_cap
    ((Nat.le_of_lt_succ Φ.f.isLt).trans (Φ.p_le_S m)) hS
  have hl := Φ.layers_encode_length_le_S m
  simp only [problemEncoding, Network.encode, List.length_append]
  omega

end Autoformalization.ReLUQuadrature
