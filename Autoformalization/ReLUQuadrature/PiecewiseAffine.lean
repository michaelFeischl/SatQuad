module

public import Autoformalization.ReLUQuadrature.BasicBounds

import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Closed-interval affine pieces and the single-neuron ReLU subdivision step. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- A real function agrees with a scalar affine formula on the whole closed interval. -/
def AffineOnInterval (F : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ s t : ℝ, ∀ x : ℝ, a ≤ x → x ≤ b → F x = s * x + t

/-- A common ordered partition on which every output coordinate is affine.
Repeated endpoints are allowed and do not increase the number of distinct pieces. -/
structure AffinePartition {ι : Type*} (F : ℝ → ι → ℝ) (a b : ℝ) where
  numPieces : ℕ
  numPieces_pos : 0 < numPieces
  point : Fin (numPieces + 1) → ℝ
  monotone_point : Monotone point
  first_point : point 0 = a
  last_point : point (Fin.last numPieces) = b
  affine_cell : ∀ (i : Fin numPieces) (j : ι),
    AffineOnInterval (fun x => F x j) (point i.castSucc) (point i.succ)

/-- A vector-valued affine function has the literal one-cell partition. -/
def AffinePartition.oneCell {ι : Type*} (F : ℝ → ι → ℝ) (a b : ℝ)
    (hab : a ≤ b) (h : ∀ j, AffineOnInterval (fun x => F x j) a b) :
    AffinePartition F a b where
  numPieces := 1
  numPieces_pos := by decide
  point := ![a, b]
  monotone_point := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    exact hab
  first_point := rfl
  last_point := rfl
  affine_cell := by
    intro i j
    fin_cases i
    exact h j

/-- The literal two-cell partition obtained by inserting one point. -/
def AffinePartition.twoCells {ι : Type*} (F : ℝ → ι → ℝ) (a c b : ℝ)
    (hac : a ≤ c) (hcb : c ≤ b)
    (hl : ∀ j, AffineOnInterval (fun x => F x j) a c)
    (hr : ∀ j, AffineOnInterval (fun x => F x j) c b) : AffinePartition F a b where
  numPieces := 2
  numPieces_pos := by decide
  point := ![a, c, b]
  monotone_point := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · exact hac
    · exact hcb
  first_point := rfl
  last_point := rfl
  affine_cell := by
    intro i j
    fin_cases i
    · exact hl j
    · exact hr j

namespace AffineOnInterval

theorem affine (s t a b : ℝ) : AffineOnInterval (fun x => s * x + t) a b :=
  ⟨s, t, fun _ _ _ => rfl⟩

theorem mono {F : ℝ → ℝ} {a b c d : ℝ} (h : AffineOnInterval F a b)
    (hac : a ≤ c) (hdb : d ≤ b) : AffineOnInterval F c d := by
  obtain ⟨s, t, h⟩ := h
  exact ⟨s, t, fun x hcx hxd => h x (hac.trans hcx) (hxd.trans hdb)⟩

theorem congr {F G : ℝ → ℝ} {a b : ℝ} (h : AffineOnInterval F a b)
    (hFG : ∀ x : ℝ, a ≤ x → x ≤ b → F x = G x) : AffineOnInterval G a b := by
  obtain ⟨s, t, h⟩ := h
  exact ⟨s, t, fun x hax hxb => (hFG x hax hxb).symm.trans (h x hax hxb)⟩

theorem relu_of_nonneg {F : ℝ → ℝ} {a b : ℝ} (h : AffineOnInterval F a b)
    (hF : ∀ x : ℝ, a ≤ x → x ≤ b → 0 ≤ F x) :
    AffineOnInterval (fun x => max 0 (F x)) a b :=
  h.congr fun x hax hxb => (max_eq_right (hF x hax hxb)).symm

theorem relu_of_nonpos {F : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ x : ℝ, a ≤ x → x ≤ b → F x ≤ 0) :
    AffineOnInterval (fun x => max 0 (F x)) a b := by
  refine ⟨0, 0, ?_⟩
  intro x hax hxb
  change max 0 (F x) = 0 * x + 0
  rw [max_eq_left (hF x hax hxb), zero_mul, zero_add]

end AffineOnInterval

/-- A scalar affine preactivation needs at most one cut after ReLU.
Zero slopes, roots at endpoints, and roots outside the interval are included. -/
theorem relu_affine_split (s t a b : ℝ) (hab : a ≤ b) :
    ∃ c : ℝ, a ≤ c ∧ c ≤ b ∧
      AffineOnInterval (fun x => max 0 (s * x + t)) a c ∧
      AffineOnInterval (fun x => max 0 (s * x + t)) c b := by
  by_cases hs0 : s = 0
  · refine ⟨a, le_rfl, hab, ?_, ?_⟩ <;>
      exact ⟨0, max 0 t, fun x _ _ => by simp only [hs0, zero_mul, zero_add]⟩
  let r : ℝ := -t / s
  have hr : s * r + t = 0 := by
    dsimp [r]
    field_simp
    ring
  rcases le_total 0 s with hs | hs
  · have hmono : Monotone (fun x : ℝ => s * x + t) :=
      fun _ _ hxy => add_le_add (mul_le_mul_of_nonneg_left hxy hs) le_rfl
    by_cases hra : r ≤ a
    · have hpos : ∀ x : ℝ, a ≤ x → x ≤ b → 0 ≤ s * x + t := by
        intro x hax _
        simpa only [hr] using hmono (hra.trans hax)
      have hall := (AffineOnInterval.affine s t a b).relu_of_nonneg hpos
      exact ⟨a, le_rfl, hab, hall.mono le_rfl hab, hall⟩
    by_cases hbr : b ≤ r
    · have hneg : ∀ x : ℝ, a ≤ x → x ≤ b → s * x + t ≤ 0 := by
        intro x _ hxb
        simpa only [hr] using hmono (hxb.trans hbr)
      have hall := AffineOnInterval.relu_of_nonpos hneg
      exact ⟨b, hab, le_rfl, hall, hall.mono hab le_rfl⟩
    refine ⟨r, (le_of_not_ge hra), (le_of_not_ge hbr), ?_, ?_⟩
    · apply AffineOnInterval.relu_of_nonpos
      intro x _ hxr
      simpa only [hr] using hmono hxr
    · apply (AffineOnInterval.affine s t r b).relu_of_nonneg
      intro x hrx _
      simpa only [hr] using hmono hrx
  · have hanti : Antitone (fun x : ℝ => s * x + t) :=
      fun _ _ hxy => add_le_add (mul_le_mul_of_nonpos_left hxy hs) le_rfl
    by_cases hra : r ≤ a
    · have hneg : ∀ x : ℝ, a ≤ x → x ≤ b → s * x + t ≤ 0 := by
        intro x hax _
        simpa only [hr] using hanti (hra.trans hax)
      have hall := AffineOnInterval.relu_of_nonpos hneg
      exact ⟨a, le_rfl, hab, hall.mono le_rfl hab, hall⟩
    by_cases hbr : b ≤ r
    · have hpos : ∀ x : ℝ, a ≤ x → x ≤ b → 0 ≤ s * x + t := by
        intro x _ hxb
        simpa only [hr] using hanti (hxb.trans hbr)
      have hall := (AffineOnInterval.affine s t a b).relu_of_nonneg hpos
      exact ⟨b, hab, le_rfl, hall, hall.mono hab le_rfl⟩
    refine ⟨r, (le_of_not_ge hra), (le_of_not_ge hbr), ?_, ?_⟩
    · apply (AffineOnInterval.affine s t a r).relu_of_nonneg
      intro x _ hxr
      simpa only [hr] using hanti hxr
    · apply AffineOnInterval.relu_of_nonpos
      intro x hrx _
      simpa only [hr] using hanti hrx

/-- The subdivision theorem applies to an affine function known only on the current cell. -/
theorem AffineOnInterval.relu_split {F : ℝ → ℝ} {a b : ℝ}
    (h : AffineOnInterval F a b) (hab : a ≤ b) :
    ∃ c : ℝ, a ≤ c ∧ c ≤ b ∧
      AffineOnInterval (fun x => max 0 (F x)) a c ∧
      AffineOnInterval (fun x => max 0 (F x)) c b := by
  obtain ⟨s, t, hF⟩ := h
  obtain ⟨c, hac, hcb, hl, hr⟩ := relu_affine_split s t a b hab
  refine ⟨c, hac, hcb, hl.congr ?_, hr.congr ?_⟩
  · intro x hax hxc
    rw [hF x hax (hxc.trans hcb)]
  · intro x hcx hxb
    rw [hF x (hac.trans hcx) hxb]

/-- A scalar affine input followed by ReLU admits a common partition with at most two cells. -/
theorem AffineOnInterval.exists_relu_partition {F : ℝ → ℝ} {a b : ℝ}
    (h : AffineOnInterval F a b) (hab : a ≤ b) :
    ∃ P : AffinePartition (fun x (_ : Fin 1) => max 0 (F x)) a b,
      P.numPieces ≤ 2 := by
  obtain ⟨c, hac, hcb, hl, hr⟩ := h.relu_split hab
  exact ⟨AffinePartition.twoCells _ a c b hac hcb (fun _ => hl) (fun _ => hr), le_rfl⟩

end Autoformalization.ReLUQuadrature
