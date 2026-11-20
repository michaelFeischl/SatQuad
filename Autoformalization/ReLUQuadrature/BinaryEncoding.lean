module

public import Autoformalization.ReLUQuadrature.Semantics.EncodeInt
public import Autoformalization.ReLUQuadrature.Semantics.ReadMachineWord

/-! Exact prefix decoding and injectivity of the frozen binary word encodings. -/

public section

namespace Autoformalization.ReLUQuadrature

/-- The machine's word-transfer encoding is exactly the network's natural encoding. -/
@[simp] theorem machineWordCode_eq_encodeNat (n : ℕ) : machineWordCode n = encodeNat n := rfl

/-- A unary length prefix and terminator add exactly one bit beyond two payload lengths. -/
@[simp] theorem encodeNat_length (n : ℕ) : (encodeNat n).length = 2 * n.bits.length + 1 := by
  simp only [encodeNat, List.length_append, List.length_replicate, List.length_singleton]
  omega

private theorem fold_bits (n : ℕ) :
    n.bits.foldr (fun bit acc => 2 * acc + if bit then 1 else 0) 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp only [Nat.zero_bits, List.foldr_nil]
  | bit b n hb ih =>
      rw [Nat.bits_append_bit n b hb, List.foldr_cons, ih, Nat.bit_val]
      cases b <;> rfl

private theorem takeWhile_unaryPrefix (n : ℕ) (rest : List Bool) :
    (List.replicate n true ++ false :: rest).takeWhile id = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, List.cons_append,
        List.takeWhile_cons_of_pos (show id true = true from rfl), ih]

private theorem dropWhile_unaryPrefix (n : ℕ) (rest : List Bool) :
    (List.replicate n true ++ false :: rest).dropWhile id = false :: rest := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, List.cons_append,
        List.dropWhile_cons_of_pos (show id true = true from rfl), ih]

/-- Decoding consumes precisely one encoded natural and preserves every following bit. -/
@[simp] theorem readMachineWord_encodeNat_append (n : ℕ) (rest : List Bool) :
    readMachineWord (encodeNat n ++ rest) = some (n, rest, 2 * n.bits.length + 1) := by
  have hprefix : encodeNat n ++ rest =
      List.replicate n.bits.length true ++ false :: (n.bits ++ rest) := by
    simp only [encodeNat, List.append_assoc, List.cons_append, List.nil_append]
  rw [hprefix]
  unfold readMachineWord
  rw [takeWhile_unaryPrefix, List.length_replicate, dropWhile_unaryPrefix]
  simp only [List.take_append_length, List.drop_append_length, fold_bits, ne_eq,
    not_true_eq_false, ite_false]

/-- Decoding the complete canonical word leaves an empty input stream. -/
@[simp] theorem readMachineWord_encodeNat (n : ℕ) :
    readMachineWord (encodeNat n) = some (n, [], 2 * n.bits.length + 1) := by
  simpa only [List.append_nil] using readMachineWord_encodeNat_append n []

/-- Distinct naturals have distinct canonical binary encodings. -/
theorem encodeNat_injective : Function.Injective encodeNat := by
  intro n m h
  have hdecoded := congrArg readMachineWord h
  rw [readMachineWord_encodeNat, readMachineWord_encodeNat] at hdecoded
  exact congrArg Prod.fst (Option.some.inj hdecoded)

/-- The signed encoding preserves both the sign and the absolute value. -/
theorem encodeInt_injective : Function.Injective encodeInt := by
  intro z w h
  simp only [encodeInt, List.singleton_append, List.cons.injEq] at h
  have habs := encodeNat_injective h.2
  have hsign := h.1
  cases z <;> cases w <;> simp_all <;> omega

end Autoformalization.ReLUQuadrature
