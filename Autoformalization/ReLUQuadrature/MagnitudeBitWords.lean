module

public import Autoformalization.ReLUQuadrature.BitReferenceWords
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.GetD

/-! Canonical high-first magnitude digits for the existing rest-first multiplier. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Canonical magnitude digits in physical high-first order, with the zero magnitude empty. -/
def magnitudeBitWords (a : ℕ) : List ℕ := a.bits.reverse.map Bool.toNat

theorem magnitudeBitWords_length (a : ℕ) : (magnitudeBitWords a).length=a.bits.length := by
  simp [magnitudeBitWords]

/-- The actual bit-reference loop with references0/1 emits the canonical magnitude digit list. -/
theorem bitReferenceWords_bits_length (a : ℕ) :
    bitReferenceWords a.bits.length a 0 false=magnitudeBitWords a := by
  apply List.ext_getElem
  · simp [bitReferenceWords_length,magnitudeBitWords_length]
  · intro i hi hj
    have hi' : i<a.bits.length := by simpa only [bitReferenceWords_length] using hi
    have hrev : a.bits.length-1-i<a.bits.length := by omega
    simp only [bitReferenceWords,List.getElem_ofFn,Bool.xor_false,Nat.zero_add,
      magnitudeBitWords,List.getElem_map,List.getElem_reverse,Nat.testBit_eq_inth,
      List.getI_eq_getElem a.bits hrev]

theorem magnitudeBitWords_get (a : ℕ) (i : Fin a.bits.length) :
    (magnitudeBitWords a)[i.val]'(by rw [magnitudeBitWords_length]; exact i.isLt)=
      (a.testBit (a.bits.length-1-i.val)).toNat := by
  simpa only [bitReferenceWords_bits_length,Bool.xor_false,Nat.zero_add] using
    bitReferenceWords_get a.bits.length a 0 false i

end Autoformalization.ReLUQuadrature
