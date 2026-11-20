module

public import Autoformalization.ReLUQuadrature.SignedConstantBits
public import Autoformalization.ReLUQuadrature.MachineMemory

/-! Literal reference tables for natural binary digits with an optional source-sign complement. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- The actual false/true wire references in MSB-first order, permitting leading zeros. -/
def bitReferenceWords (B a n : ℕ) (negate : Bool) : List ℕ :=
  List.ofFn fun i : Fin B => n+(Bool.xor (a.testBit (B-1-i.val)) negate).toNat

theorem bitReferenceWords_length (B a n : ℕ) (negate : Bool) :
    (bitReferenceWords B a n negate).length=B := by simp [bitReferenceWords]

theorem bitReferenceWords_get (B a n : ℕ) (negate : Bool) (i : Fin B) :
    (bitReferenceWords B a n negate)[i.val]'(by rw [bitReferenceWords_length]; exact i.isLt)=
      n+(Bool.xor (a.testBit (B-1-i.val)) negate).toNat := by simp [bitReferenceWords]

/-- One right shift removes exactly the last source digit. -/
theorem bitReferenceWords_succ (B a n : ℕ) (negate : Bool) :
    bitReferenceWords (B+1) a n negate=
      bitReferenceWords B (a/2) n negate++[n+(Bool.xor (a.testBit 0) negate).toNat] := by
  unfold bitReferenceWords
  rw [List.ofFn_succ_last]
  congr 1
  · congr 1
    funext i
    simp only [Nat.testBit_div_two,Fin.val_castSucc]
    rw [show B+1-1-i.val=(B-1-i.val)+1 by omega]
  · simp

/-- Reverse-order physical writes give the same canonical contiguous table. -/
theorem storeWordsMemory_bitReferenceWords_succ (memory : ℕ→ℕ) (base B a n : ℕ) (negate : Bool) :
    storeWordsMemory memory base (bitReferenceWords (B+1) a n negate)=
      storeWordsMemory
        (fun i => if i=base+B then n+(Bool.xor (a.testBit 0) negate).toNat else memory i)
        base (bitReferenceWords B (a/2) n negate) := by
  rw [bitReferenceWords_succ,storeWordsMemory_append,bitReferenceWords_length]
  simp only [storeWordsMemory]
  rw [storeWordsMemory_update_outside _ base _ (base+B) _
    (Or.inr (by rw [bitReferenceWords_length]))]

end Autoformalization.ReLUQuadrature
