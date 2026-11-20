module

public import Autoformalization.ReLUQuadrature.EncodingSize
import Mathlib.Data.Nat.Size

/-! Literal little-endian bit arrays for the count numerator's linear carry update. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Value of an arbitrary low-first Boolean list, including high zero padding. -/
def lowBitsValue (bits : List Bool) : ℕ := bits.foldr (fun bit acc => 2*acc+bit.toNat) 0

@[simp] theorem lowBitsValue_nil : lowBitsValue []=0 := rfl

@[simp] theorem lowBitsValue_cons (bit : Bool) (bits : List Bool) :
    lowBitsValue (bit::bits)=2*lowBitsValue bits+bit.toNat := rfl

/-- Canonical Mathlib bits and the actual answer payload have this same value. -/
@[simp] theorem lowBitsValue_bits (n : ℕ) : lowBitsValue n.bits=n := by
  induction n using Nat.binaryRec' with
  | zero => simp only [Nat.zero_bits,lowBitsValue_nil]
  | bit bit n hb ih =>
    rw [Nat.bits_append_bit n bit hb,lowBitsValue_cons,ih,Nat.bit_val]

theorem lowBitsValue_append (xs ys : List Bool) :
    lowBitsValue (xs++ys)=lowBitsValue xs+2^xs.length*lowBitsValue ys := by
  induction xs with
  | nil => simp
  | cons bit xs ih =>
    simp only [List.cons_append,lowBitsValue_cons,List.length_cons,ih,pow_succ]
    ring

@[simp] theorem lowBitsValue_false_replicate (n : ℕ) :
    lowBitsValue (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih]

@[simp] theorem lowBitsValue_pad (bits : List Bool) (padding : ℕ) :
    lowBitsValue (bits++List.replicate padding false)=lowBitsValue bits := by
  simp [lowBitsValue_append]

/-- A carry moves through true bits and stops at the first false bit, extending if necessary. -/
def incrementLowBits : List Bool → List Bool
  | [] => [true]
  | false::rest => true::rest
  | true::rest => false::incrementLowBits rest

/-- Exact arithmetic meaning on every list, without a normalization precondition. -/
theorem lowBitsValue_increment (bits : List Bool) :
    lowBitsValue (incrementLowBits bits)=lowBitsValue bits+1 := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    cases bit <;> simp [incrementLowBits,ih]
    omega

theorem incrementLowBits_length_le (bits : List Bool) :
    (incrementLowBits bits).length ≤ bits.length+1 := by
  induction bits with
  | nil => simp [incrementLowBits]
  | cons bit bits ih => cases bit <;> simp_all [incrementLowBits]

/-- This is the literal carry scan later executed on consecutive RAM cells. -/
theorem incrementLowBits_carry (carry : ℕ) (rest : List Bool) :
    incrementLowBits (List.replicate carry true++false::rest)=
      List.replicate carry false++true::rest := by
  induction carry with
  | zero => rfl
  | succ carry ih => simp [List.replicate_succ,incrementLowBits,ih]

/-- Appending one zero guarantees that the carry terminates inside the array. -/
theorem exists_lowBits_carry (bits : List Bool) :
    ∃ carry rest, bits++[false]=List.replicate carry true++false::rest := by
  induction bits with
  | nil => exact ⟨0,[],rfl⟩
  | cons bit bits ih =>
    cases bit with
    | false => exact ⟨0,bits++[false],rfl⟩
    | true =>
      obtain ⟨carry,rest,h⟩ := ih
      exact ⟨carry+1,rest,by simp [List.replicate_succ,h]⟩

/-- Incrementing the high suffix adds exactly the corresponding power of two. -/
theorem lowBitsValue_increment_suffix (initial suffix : List Bool) :
    lowBitsValue (initial++incrementLowBits suffix)=
      lowBitsValue (initial++suffix)+2^initial.length := by
  rw [lowBitsValue_append,lowBitsValue_append,lowBitsValue_increment,Nat.mul_add,Nat.mul_one]
  omega

/-- Every finite padded bit array is its canonical payload followed by zero cells. -/
theorem lowBitsValue_bits_padding (bits : List Bool) :
    ∃ padding, bits=(lowBitsValue bits).bits++List.replicate padding false := by
  induction bits with
  | nil => exact ⟨0,rfl⟩
  | cons bit bits ih =>
    obtain ⟨padding,h⟩ := ih
    by_cases hz : lowBitsValue bits=0
    · cases bit with
      | false =>
        refine ⟨padding+1,?_⟩
        simpa [lowBitsValue_cons,hz,Nat.zero_bits,List.replicate_succ] using congrArg (List.cons false) h
      | true =>
        refine ⟨padding,?_⟩
        simpa [lowBitsValue_cons,hz,Nat.one_bits] using congrArg (List.cons true) h
    · have hb : lowBitsValue bits=0 → bit=true := fun hh => False.elim (hz hh)
      refine ⟨padding,?_⟩
      rw [lowBitsValue_cons,show 2*lowBitsValue bits+bit.toNat=Nat.bit bit (lowBitsValue bits) by
        cases bit <;> simp [Nat.bit_val],Nat.bits_append_bit _ bit hb]
      exact congrArg (List.cons bit) h

/-- The exact canonical payload is the initial segment ending at its highest true bit. -/
theorem lowBitsValue_bits_take (bits : List Bool) :
    bits.take (lowBitsValue bits).bits.length=(lowBitsValue bits).bits := by
  obtain ⟨padding,h⟩ := lowBitsValue_bits_padding bits
  conv_lhs => rw [h]
  simpa only [lowBitsValue_pad,lowBitsValue_bits] using
    (List.take_append_length (l₁ := (lowBitsValue bits).bits) (l₂ := List.replicate padding false))

theorem lowBitsValue_bits_length_le (bits : List Bool) :
    (lowBitsValue bits).bits.length ≤ bits.length := by
  obtain ⟨padding,h⟩ := lowBitsValue_bits_padding bits
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  omega

/-- Length through the highest true bit; high zero padding contributes nothing. -/
def significantBitsLength : List Bool → ℕ
  | [] => 0
  | bit::rest => if significantBitsLength rest=0 then bit.toNat else significantBitsLength rest+1

/-- The simple bit scan computes the exact canonical payload length. -/
theorem significantBitsLength_eq (bits : List Bool) :
    significantBitsLength bits=(lowBitsValue bits).bits.length := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    by_cases hz : lowBitsValue bits=0
    · cases bit <;> simp [significantBitsLength,ih,lowBitsValue_cons,hz,Nat.zero_bits,Nat.one_bits]
    · have hl : (lowBitsValue bits).bits.length ≠ 0 := by
        rw [Nat.size_eq_bits_len]
        exact fun h => hz (Nat.size_eq_zero.mp h)
      have hb : lowBitsValue bits=0 → bit=true := fun h => False.elim (hz h)
      simp only [significantBitsLength,ih,hl,ite_false,lowBitsValue_cons]
      rw [show 2*lowBitsValue bits+bit.toNat=Nat.bit bit (lowBitsValue bits) by cases bit <;> simp [Nat.bit_val],
        Nat.bits_append_bit _ bit hb,List.length_cons]

/-- Forward scan of actual bits, retaining the last true position plus one. -/
def scanSignificantBits : List Bool → ℕ → ℕ → ℕ
  | [], _, last => last
  | bit::rest, position, last => scanSignificantBits rest (position+1) (if bit then position+1 else last)

/-- A preceding last-true index is retained exactly when the suffix contains no true bits. -/
theorem scanSignificantBits_eq (bits : List Bool) (position last : ℕ) (h : last ≤ position) :
    scanSignificantBits bits position last=
      if significantBitsLength bits=0 then last else position+significantBitsLength bits := by
  induction bits generalizing position last with
  | nil => rfl
  | cons bit bits ih =>
    rw [scanSignificantBits,ih _ _ (by cases bit <;> simp; omega)]
    by_cases hz : significantBitsLength bits=0
    · cases bit <;> simp [significantBitsLength,hz]
    · cases bit <;> simp [significantBitsLength,hz,Nat.add_assoc,Nat.add_comm]

/-- The forward scan starting at zero returns the exact encoded payload length. -/
theorem scanSignificantBits_zero (bits : List Bool) :
    scanSignificantBits bits 0 0=(lowBitsValue bits).bits.length := by
  rw [scanSignificantBits_eq bits 0 0 (by omega)]
  split <;> simp_all [significantBitsLength_eq]

/-- Incrementing at an in-array position adds the corresponding binary power. -/
theorem lowBitsValue_increment_at (bits : List Bool) (m : ℕ) (hm : m ≤ bits.length) :
    lowBitsValue (bits.take m++incrementLowBits (bits.drop m))=lowBitsValue bits+2^m := by
  rw [lowBitsValue_increment_suffix,List.take_append_drop,List.length_take,Nat.min_eq_left hm]

/-- A concrete padded array for the unreduced numerator before its one carry update. -/
def numeratorInitialBits (count m : ℕ) : List Bool :=
  false::(count.bits++List.replicate (m+1) false)

/-- The actual carry update of this array represents the frozen zero-precision-safe numerator. -/
theorem numeratorInitialBits_increment_value (count m : ℕ) :
    lowBitsValue ((numeratorInitialBits count m).take m++
      incrementLowBits ((numeratorInitialBits count m).drop m))=2*count+2^m := by
  rw [lowBitsValue_increment_at _ m (by simp [numeratorInitialBits]; omega)]
  simp [numeratorInitialBits]

theorem numeratorInitialBits_length (count m : ℕ) :
    (numeratorInitialBits count m).length=count.bits.length+m+2 := by
  simp [numeratorInitialBits]
  omega

/-- There is always an in-buffer zero at which the numerator carry terminates. -/
theorem numeratorInitialBits_carry (count m : ℕ) :
    ∃ carry rest, (numeratorInitialBits count m).drop m=
      List.replicate carry true++false::rest := by
  have hsplit : numeratorInitialBits count m=
      (false::count.bits++List.replicate m false)++[false] := by
    simp [numeratorInitialBits,List.replicate_add,List.append_assoc]
  rw [hsplit,List.drop_append_of_le_length (by simp; omega)]
  exact exists_lowBits_carry _

/-- Zero padding makes the numerator carry update preserve the allocated array length. -/
theorem numeratorInitialBits_increment_length (count m : ℕ) :
    ((numeratorInitialBits count m).take m++
      incrementLowBits ((numeratorInitialBits count m).drop m)).length=
        (numeratorInitialBits count m).length := by
  obtain ⟨carry,rest,h⟩ := numeratorInitialBits_carry count m
  have hlen : (incrementLowBits ((numeratorInitialBits count m).drop m)).length=
      ((numeratorInitialBits count m).drop m).length := by
    rw [h,incrementLowBits_carry]
    simp
  rw [List.length_append,hlen]
  simp only [List.length_take,List.length_drop]
  omega

end Autoformalization.ReLUQuadrature
