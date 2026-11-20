module

public import Autoformalization.ReLUQuadrature.BinaryEncoding
public import Autoformalization.ReLUQuadrature.Semantics.CountingCNFEncode
public import Autoformalization.ReLUQuadrature.Semantics.WordLength

import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring
import Init.Omega

/-! Length bounds for the actual self-delimiting list and width-three CNF encodings. -/

public section

namespace Autoformalization.ReLUQuadrature

theorem wordLength_pos (n : ℕ) : 0 < wordLength n := Nat.succ_pos _

/-- Every index at most N fits in wordLength N bits, including the zero case. -/
theorem bits_length_le_wordLength_of_le {n N : ℕ} (h : n ≤ N) :
    n.bits.length ≤ wordLength N := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (h.trans_lt Nat.lt_log2_self)

theorem encodeNat_length_le_of_le {n N : ℕ} (h : n ≤ N) :
    (encodeNat n).length ≤ 3 * wordLength N := by
  rw [encodeNat_length]
  have := bits_length_le_wordLength_of_le h
  have := wordLength_pos N
  omega

/-- Exact length of the literal prefixed list encoding. -/
theorem encodeList_length {α : Type} (encode : α → List Bool) (xs : List α) :
    (encodeList encode xs).length = (encodeNat xs.length).length +
      (xs.map (fun x => (encode x).length)).sum := by
  simp only [encodeList, List.length_append, List.length_flatMap]

/-- A per-element encoding bound controls the actual flat concatenation. -/
theorem encodeList_length_le {α : Type} (encode : α → List Bool) (xs : List α) (cap : ℕ)
    (h : ∀ x ∈ xs, (encode x).length ≤ cap) :
    (encodeList encode xs).length ≤ (encodeNat xs.length).length + xs.length * cap := by
  have hflat : ∀ ys : List α, (∀ x ∈ ys, (encode x).length ≤ cap) →
      (ys.flatMap encode).length ≤ ys.length * cap := by
    intro ys
    induction ys with
    | nil => intro _; simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul, Nat.le_refl]
    | cons y ys ih =>
      intro hy
      have hy0 := hy y List.mem_cons_self
      have htail := ih (fun x hx => hy x (List.mem_cons_of_mem y hx))
      simpa only [List.flatMap_cons, List.length_append, List.length_cons,
        Nat.add_mul, Nat.one_mul, Nat.add_comm] using Nat.add_le_add hy0 htail
  simpa only [encodeList, List.length_append] using Nat.add_le_add_left (hflat xs h) _

/-- The literal variable-index-plus-polarity encoding is logarithmic in its carrier. -/
theorem literal_encoding_length_le {v N : ℕ} (hv : v ≤ N) (literal : Fin v × Bool) :
    (encodeNat literal.1.val ++ [literal.2]).length ≤ 4 * wordLength N := by
  have hcode := encodeNat_length_le_of_le (literal.1.isLt.le.trans hv)
  have hW := wordLength_pos N
  simp only [List.length_append, List.length_singleton]
  omega

/-- A clause of width at most three needs at most seventeen index words in this encoding. -/
theorem clause_encoding_length_le {v N : ℕ} (hv : v ≤ N)
    (clause : Std.Sat.CNF.Clause (Fin v)) (hclause : clause.size ≤ 3) :
    (encodeList (fun literal : Fin v × Bool => encodeNat literal.1.val ++ [literal.2])
      clause.literals).length ≤ 17 * wordLength N := by
  have hprefix : (encodeNat clause.literals.length).length ≤ 5 := by
    rw [Std.Sat.CNF.Clause.length_literals, encodeNat_length]
    have hs : clause.size.bits.length ≤ 2 := by
      rw [Nat.size_eq_bits_len]
      apply Nat.size_le.mpr
      change clause.size < 4
      omega
    omega
  have h := encodeList_length_le
    (fun literal : Fin v × Bool => encodeNat literal.1.val ++ [literal.2])
    clause.literals (4 * wordLength N) (fun literal _ => literal_encoding_length_le hv literal)
  rw [Std.Sat.CNF.Clause.length_literals] at h hprefix
  have hmul := Nat.mul_le_mul_right (4 * wordLength N) hclause
  have hW := wordLength_pos N
  omega

/-- The actual CNF encoding is O((variables+clauses+1) log(variables+clauses+1)). -/
theorem CountingCNF.encode_length_le (β : CountingCNF)
    (hwidth : ∀ clause ∈ β.formula.clauses.toList, clause.size ≤ 3) :
    β.encode.length ≤ 20 * (β.numVars + β.formula.clauses.size + 1) *
      wordLength (β.numVars + β.formula.clauses.size + 1) := by
  let N := β.numVars + β.formula.clauses.size + 1
  let W := wordLength N
  have hv : β.numVars ≤ N := by dsimp only [N]; omega
  have hc : β.formula.clauses.toList.length ≤ N := by
    simp only [Array.length_toList]
    dsimp only [N]
    omega
  have hvars : (encodeNat β.numVars).length ≤ 3 * W := encodeNat_length_le_of_le hv
  have hheader : (encodeNat β.formula.clauses.toList.length).length ≤ 3 * W :=
    encodeNat_length_le_of_le hc
  have hclauses := encodeList_length_le
    (fun clause : Std.Sat.CNF.Clause (Fin β.numVars) =>
      encodeList (fun literal : Fin β.numVars × Bool => encodeNat literal.1.val ++ [literal.2])
        clause.literals)
    β.formula.clauses.toList (17 * W)
    (fun clause hmem => clause_encoding_length_le hv clause (hwidth clause hmem))
  change β.encode.length ≤ 20 * N * W
  calc
    _ ≤ 3 * W + (3 * W + β.formula.clauses.size * (17 * W)) := by
      unfold CountingCNF.encode
      rw [List.length_append]
      exact Nat.add_le_add hvars ((hclauses.trans (Nat.add_le_add_right hheader _)).trans_eq
        (by rw [Array.length_toList]))
    _ = (6 + 17 * β.formula.clauses.size) * W := by ring
    _ ≤ 20 * N * W := Nat.mul_le_mul_right W (by dsimp only [N]; omega)

end Autoformalization.ReLUQuadrature
