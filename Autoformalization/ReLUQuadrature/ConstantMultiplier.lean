module

public import Autoformalization.ReLUQuadrature.RippleAdder
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-! Literal unsigned constant multiplication by low-first coefficient bits. -/

public section
namespace Autoformalization.ReLUQuadrature

/-- Drop the MSB and append a false LSB, retaining the word's fixed width. -/
@[expose] def doubleWord {B : ℕ} (word : Fin B → Bool) : Fin B → Bool :=
  fun i => if h : i.val + 1 < B then word ⟨i.val + 1, h⟩ else false

theorem bitsValue_doubleWord {B : ℕ} (word : Fin B → Bool) :
    bitsValue (doubleWord word) = (2 * bitsValue word) % 2 ^ B := by
  cases B with
  | zero => simp only [bitsValue_zero, mul_zero, Nat.zero_mod]
  | succ B =>
      have he : doubleWord word = Fin.snoc (fun i : Fin B => word i.succ) false := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [doubleWord]
        · simp only [doubleWord, Fin.val_castSucc, Fin.snoc_castSucc]
          rw [dite_eq_left (by omega)]
          rfl
      have ht : 2 * bitsValue (fun i : Fin B => word i.succ) < 2 ^ (B + 1) := by
        have h := bitsValue_lt_two_pow (fun i : Fin B => word i.succ)
        rw [pow_succ]
        omega
      rw [he, bitsValue_snoc, bitsValue_succ word]
      simp only [Bool.toNat_false, add_zero]
      have hform : 2 * ((word 0).toNat * 2 ^ B + bitsValue (fun i : Fin B => word i.succ)) =
          2 * bitsValue (fun i : Fin B => word i.succ) + 2 ^ (B + 1) * (word 0).toNat := by
        rw [pow_succ]
        ring
      rw [hform, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

namespace BooleanCircuit

/-- One shared false gate supplies the entire zero word. -/
@[expose] def zeroWord (B : ℕ) : BooleanCircuit B B where
  wires := B + 1
  chain := GateChain.inputs.append (.fixed false)
  outputs := fun _ => Fin.last B

/-- Shift an actual circuit output, with an additional literal zero output port. -/
@[expose] def doubleWithZero {B : ℕ} (c : BooleanCircuit B B) : BooleanCircuit B (B + 1) where
  wires := c.wires + 1
  chain := c.chain.append (.fixed false)
  outputs := Fin.lastCases (Fin.last c.wires) (fun i =>
    if h : i.val + 1 < B then (c.outputs ⟨i.val + 1, h⟩).castSucc else Fin.last c.wires)

/-- Adder inputs are original input, doubled previous result, and the literal false carry. -/
@[expose] def multiplierWiring {B : ℕ} (c : BooleanCircuit B B) :
    Fin (B + B + 1) → Fin (doubleWithZero c).wires :=
  Fin.lastCases ((doubleWithZero c).outputs (Fin.last B))
    (Fin.addCases ((doubleWithZero c).chain.inputWire)
      (fun i => (doubleWithZero c).outputs i.castSucc))

/-- Compile one known coefficient bit, optionally adding the original input. -/
@[expose] def multiplierStep {B : ℕ} (bit : Bool) (c : BooleanCircuit B B) :
    BooleanCircuit B B :=
  if bit then
    { wires := (doubleWithZero c).wires + (rippleAdder B).chain.gateCount
      chain := ((doubleWithZero c).chain.splice (rippleAdder B).chain (multiplierWiring c)).1
      outputs := fun i =>
        ((doubleWithZero c).chain.splice (rippleAdder B).chain (multiplierWiring c)).2
          ((rippleAdder B).outputs i.castSucc) }
  else
    { wires := (doubleWithZero c).wires
      chain := (doubleWithZero c).chain
      outputs := fun i => (doubleWithZero c).outputs i.castSucc }

/-- Coefficient digits are least-significant first; all input/output words remain MSB-first. -/
@[expose] def constantMultiplier (B : ℕ) : List Bool → BooleanCircuit B B
  | [] => zeroWord B
  | bit :: rest => multiplierStep bit (constantMultiplier B rest)

theorem eval_zeroWord (B : ℕ) (input : Fin B → Bool) :
    (zeroWord B).eval input = fun _ => false := by
  funext i
  exact GateChain.eval_append_last .inputs (.fixed false) input

theorem eval_doubleWithZero {B : ℕ} (c : BooleanCircuit B B) (input : Fin B → Bool) :
    (doubleWithZero c).eval input = Fin.lastCases false (doubleWord (c.eval input)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [doubleWithZero, eval, Fin.lastCases_last, GateChain.eval_append_last, Gate.eval]
  · simp only [doubleWithZero, eval, Fin.lastCases_castSucc, doubleWord]
    split
    · exact GateChain.eval_append_castSucc c.chain (.fixed false) input _
    · exact GateChain.eval_append_last c.chain (.fixed false) input

theorem multiplierWiring_eval {B : ℕ} (c : BooleanCircuit B B) (input : Fin B → Bool) :
    (fun i => (doubleWithZero c).chain.eval input (multiplierWiring c i)) =
      Fin.lastCases false (Fin.addCases input (doubleWord (c.eval input))) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [multiplierWiring, Fin.lastCases_last, eval] using
      congrFun (eval_doubleWithZero c input) (Fin.last B)
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [multiplierWiring, Fin.lastCases_castSucc, Fin.addCases_left] using
        (doubleWithZero c).chain.eval_inputWire input j
    · simpa only [multiplierWiring, Fin.lastCases_castSucc, Fin.addCases_right, eval] using
        congrFun (eval_doubleWithZero c input) j.castSucc

theorem eval_multiplierStep {B : ℕ} (bit : Bool) (c : BooleanCircuit B B) (input : Fin B → Bool) :
    (multiplierStep bit c).eval input =
      if bit then
        fun i => (rippleAdder B).eval
          (Fin.lastCases false (Fin.addCases input (doubleWord (c.eval input)))) i.castSucc
      else doubleWord (c.eval input) := by
  cases bit
  · funext i
    simp only [multiplierStep, Bool.false_eq_true, ↓reduceIte]
    change (doubleWithZero c).eval input i.castSucc = doubleWord (c.eval input) i
    simpa only [Fin.lastCases_castSucc] using congrFun (eval_doubleWithZero c input) i.castSucc
  · funext i
    change ((doubleWithZero c).chain.splice (rippleAdder B).chain (multiplierWiring c)).1.eval input
      (((doubleWithZero c).chain.splice (rippleAdder B).chain (multiplierWiring c)).2
        ((rippleAdder B).outputs i.castSucc)) = _
    rw [GateChain.splice_eval_suffix, multiplierWiring_eval]
    rfl

theorem multiplierStep_value {B : ℕ} (bit : Bool) (c : BooleanCircuit B B) (input : Fin B → Bool) :
    bitsValue ((multiplierStep bit c).eval input) =
      ((if bit then bitsValue input else 0) + 2 * bitsValue (c.eval input)) % 2 ^ B := by
  cases bit
  · simpa only [eval_multiplierStep, Bool.false_eq_true, ↓reduceIte, zero_add] using
      bitsValue_doubleWord (c.eval input)
  · rw [eval_multiplierStep]
    simp only [↓reduceIte]
    have h := rippleAdder_mod B
      (Fin.lastCases false (Fin.addCases input (doubleWord (c.eval input))))
    simpa only [rippleLeftWire, rippleRightWire, Fin.lastCases_castSucc,
      Fin.lastCases_last, Fin.addCases_left, Fin.addCases_right, Bool.toNat_false,
      add_zero, bitsValue_doubleWord, Nat.add_mod_mod] using h

/-- The literal coefficient-bit compiler multiplies exactly modulo the word modulus. -/
theorem constantMultiplier_value (B : ℕ) (coeffBits : List Bool) (input : Fin B → Bool) :
    bitsValue ((constantMultiplier B coeffBits).eval input) =
      (Nat.ofDigits 2 (coeffBits.map Bool.toNat) * bitsValue input) % 2 ^ B := by
  induction coeffBits with
  | nil => simp [constantMultiplier, eval_zeroWord, bitsValue]
  | cons bit rest ih =>
      rw [constantMultiplier, multiplierStep_value, ih, List.map_cons, Nat.ofDigits_cons]
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, zero_add, Nat.mul_mod_mod]
        congr 1
        ring
      · simp only [↓reduceIte, Bool.toNat_true]
        rw [← Nat.add_mod_mod, Nat.mul_mod_mod, Nat.add_mod_mod]
        congr 1
        ring

/-- The standard natural binary digits have precisely their original coefficient value. -/
theorem ofDigits_bits (a : ℕ) : Nat.ofDigits 2 (a.bits.map Bool.toNat) = a := by
  induction a using Nat.binaryRec' with
  | zero => rfl
  | bit bit a h ih =>
      rw [Nat.bits_append_bit a bit h, List.map_cons, Nat.ofDigits_cons, ih, Nat.bit_val]
      cases bit <;> simp [Nat.add_comm]

theorem constantMultiplier_bits_value (B a : ℕ) (input : Fin B → Bool) :
    bitsValue ((constantMultiplier B a.bits).eval input) = (a * bitsValue input) % 2 ^ B := by
  rw [constantMultiplier_value, ofDigits_bits]

theorem multiplierStep_gateCount {B : ℕ} (bit : Bool) (c : BooleanCircuit B B) :
    (multiplierStep bit c).gateCount = c.gateCount + 1 + (if bit then 16 * B else 0) := by
  cases bit
  · simp only [multiplierStep, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rfl
  · change ((doubleWithZero c).chain.splice (rippleAdder B).chain (multiplierWiring c)).1.gateCount = _
    rw [GateChain.splice_gateCount]
    change c.gateCount + 1 + (rippleAdder B).gateCount = _
    rw [rippleAdder_gateCount]
    rfl

/-- At most one zero gate and one B-bit adder per stored coefficient bit. -/
theorem constantMultiplier_gateCount_le (B : ℕ) (coeffBits : List Bool) :
    (constantMultiplier B coeffBits).gateCount ≤ 1 + (16 * B + 1) * coeffBits.length := by
  induction coeffBits with
  | nil => exact Nat.le_refl 1
  | cons bit rest ih =>
      rw [constantMultiplier, multiplierStep_gateCount, List.length_cons, Nat.mul_add, Nat.mul_one]
      cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- A coefficient of magnitude at most `2^p` needs at most `p+1` stored bits. -/
theorem constantMultiplier_bits_gateCount_le (B p a : ℕ) (ha : a ≤ 2 ^ p) :
    (constantMultiplier B a.bits).gateCount ≤ 1 + (16 * B + 1) * (p + 1) := by
  have hlength : a.bits.length ≤ p + 1 := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_size ha).trans_eq Nat.size_pow
  exact (constantMultiplier_gateCount_le B a.bits).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left (16 * B + 1) hlength) 1)

/-- The source coefficient subtype discharges the stored-magnitude bound directly. -/
theorem constantMultiplier_coefficient_gateCount_le {p : ℕ+} (a : Coefficient p) (B : ℕ) :
    (constantMultiplier B a.val.natAbs.bits).gateCount ≤
      1 + (16 * B + 1) * ((p : ℕ) + 1) := by
  apply constantMultiplier_bits_gateCount_le
  have h : (a.val.natAbs : ℤ) ≤ (2 : ℤ) ^ (p : ℕ) := by
    simpa only [Int.natCast_natAbs] using a.property
  exact_mod_cast h

end BooleanCircuit
end Autoformalization.ReLUQuadrature
