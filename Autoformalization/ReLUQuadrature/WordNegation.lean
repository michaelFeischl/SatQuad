module

public import Autoformalization.ReLUQuadrature.WordGates
public import Autoformalization.ReLUQuadrature.WordArithmetic
public import Autoformalization.ReLUQuadrature.ConstantCircuit

/-! Two's-complement negation using literal NOT gates and the proved word adder. -/

public section
namespace Autoformalization.ReLUQuadrature

theorem bitsValue_not_add {B : ℕ} (input : Fin B → Bool) :
    bitsValue (fun i => !input i) + bitsValue input + 1 = 2 ^ B := by
  induction B with
  | zero => simp only [bitsValue_zero, pow_zero, Nat.zero_add]
  | succ B ih =>
      have ht := ih (fun i : Fin B => input i.succ)
      rw [bitsValue_succ, bitsValue_succ input, pow_succ]
      cases input 0 <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_true,
        Bool.toNat_false, zero_mul, one_mul, zero_add] <;> omega

namespace BooleanCircuit

theorem wordToBitVec_bitwiseNot (B : ℕ) (input : Fin B → Bool) :
    wordToBitVec ((bitwiseNot B).eval input) = ~~~wordToBitVec input := by
  apply BitVec.eq_of_toNat_eq
  rw [wordToBitVec_toNat, BitVec.toNat_not, wordToBitVec_toNat]
  have he : (bitwiseNot B).eval input = fun i => !input i := funext (eval_bitwiseNot B input)
  rw [he]
  have h := bitsValue_not_add input
  omega

/-- Complement the word and add the literal encoded one, discarding carry. -/
@[expose] def negateWord (B : ℕ) : BooleanCircuit B B :=
  (addWords B).compose ((bitwiseNot B).parallel (constBits B B (signedBits B 1)))

theorem negateWord_gateCount (B : ℕ) : (negateWord B).gateCount = 17 * B + 3 := by
  rw [negateWord, compose_gateCount, parallel_gateCount, bitwiseNot_gateCount,
    constBits_gateCount, addWords_gateCount]
  omega

/-- Negation is exact as a modular word operation, including width zero. -/
theorem wordToBitVec_negateWord (B : ℕ) (input : Fin B → Bool) :
    wordToBitVec ((negateWord B).eval input) = -wordToBitVec input := by
  have he : ((bitwiseNot B).parallel (constBits B B (signedBits B 1))).eval input =
      Fin.append ((bitwiseNot B).eval input) (signedBits B 1) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using
        eval_parallel_left (bitwiseNot B) (constBits B B (signedBits B 1)) input j
    · simpa only [Fin.append_right, eval_constBits] using
        eval_parallel_right (bitwiseNot B) (constBits B B (signedBits B 1)) input j
  rw [negateWord, eval_compose, he, wordToBitVec_addWords,
    wordToBitVec_bitwiseNot, wordToBitVec_signedBits, BitVec.neg_eq_not_add]
  rfl

end BooleanCircuit
end Autoformalization.ReLUQuadrature
