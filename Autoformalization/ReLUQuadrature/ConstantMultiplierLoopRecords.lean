module

public import Autoformalization.ReLUQuadrature.MachineMultiplierStepMemory

/-! Literal source fold and exact size/fuel accounting for high-to-low multiplier generation. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Additional actual gates for a remaining MSB-first list. Every digit creates a false gate. -/
def multiplierRemainingGates (B : ℕ) (bits : List Bool) : ℕ :=
  bits.length+16*B*(bits.map Bool.toNat).sum

theorem multiplierRemainingGates_nil (B : ℕ) : multiplierRemainingGates B []=0 := by
  simp [multiplierRemainingGates]

theorem multiplierRemainingGates_cons (B : ℕ) (bit : Bool) (bits : List Bool) :
    multiplierRemainingGates B (bit::bits)=1+(if bit then 16*B else 0)+multiplierRemainingGates B bits := by
  cases bit <;> simp [multiplierRemainingGates,Nat.mul_add] <;> omega

theorem multiplierRemainingGates_le (B : ℕ) (bits : List Bool) :
    multiplierRemainingGates B bits ≤ (16*B+1)*bits.length := by
  induction bits with
  | nil => simp [multiplierRemainingGates]
  | cons bit bits ih =>
    rw [multiplierRemainingGates_cons,List.length_cons]
    cases bit <;> simp only [Bool.false_eq_true,↓reduceIte] <;> nlinarith only [ih]

/-- This is equality of the actual circuit data, not just equality of its evaluation. -/
theorem BooleanCircuit.constantMultiplier_foldl_reverse (B : ℕ) (bits : List Bool) :
    bits.reverse.foldl (fun c bit => multiplierStep bit c) (zeroWord B)=constantMultiplier B bits := by
  rw [List.foldl_reverse]
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    simp only [List.foldr_cons,constantMultiplier,ih]

theorem BooleanCircuit.multiplier_foldl_gateCount {B : ℕ} (bits : List Bool) (c : BooleanCircuit B B) :
    (bits.foldl (fun c bit => multiplierStep bit c) c).gateCount=c.gateCount+multiplierRemainingGates B bits := by
  induction bits generalizing c with
  | nil => simp [multiplierRemainingGates]
  | cons bit bits ih =>
    rw [List.foldl_cons,ih,multiplierStep_gateCount,multiplierRemainingGates_cons]
    omega

/-- The loop at pc20 includes its final actual zero exit. -/
def constantMultiplierLoopFuel (B : ℕ) (bits : List Bool) : ℕ :=
  1+(bits.map (fun bit => shiftWordSteps B+7+(if bit then 194*B+9 else 0))).sum

theorem constantMultiplierLoopFuel_nil (B : ℕ) : constantMultiplierLoopFuel B []=1 := rfl

theorem constantMultiplierLoopFuel_cons (B : ℕ) (bit : Bool) (bits : List Bool) :
    constantMultiplierLoopFuel B (bit::bits)=
      shiftWordSteps B+7+(if bit then 194*B+9 else 0)+constantMultiplierLoopFuel B bits := by
  simp only [constantMultiplierLoopFuel,List.map_cons,List.sum_cons]
  omega

theorem shiftWordSteps_le (B : ℕ) : shiftWordSteps B ≤ 7*B+18 := by
  unfold shiftWordSteps
  split <;> omega

theorem constantMultiplierLoopFuel_le (B : ℕ) (bits : List Bool) :
    constantMultiplierLoopFuel B bits ≤ (201*B+34)*bits.length+1 := by
  induction bits with
  | nil => simp [constantMultiplierLoopFuel]
  | cons bit bits ih =>
    rw [constantMultiplierLoopFuel_cons,List.length_cons]
    have h := shiftWordSteps_le B
    cases bit <;> simp only [Bool.false_eq_true,↓reduceIte] <;> nlinarith only [h,ih]

/-- Actual current/spare table addresses after the remaining conditional swaps. -/
def multiplierTables : List Bool → ℕ → ℕ → ℕ × ℕ
  | [], T, O => (T,O)
  | bit::bits, T, O => multiplierTables bits (if bit then O else T) (if bit then T else O)

theorem multiplierTables_pair (bits : List Bool) (T O : ℕ) :
    multiplierTables bits T O=(T,O) ∨ multiplierTables bits T O=(O,T) := by
  induction bits generalizing T O with
  | nil => exact Or.inl rfl
  | cons bit bits ih =>
    cases bit
    · exact ih T O
    · exact (ih O T).symm

/-- Every actual earlier source circuit record remains a prefix after more multiplier steps. -/
theorem GateChain.splice_multiplier_foldl_prefix {m n B : ℕ} (base : GateChain m n)
    (c : BooleanCircuit B B) (wiring : Fin B → Fin n) (bits : List Bool) :
    (base.splice c.chain wiring).1.ramWords <+:
      (base.splice (bits.foldl (fun d bit => BooleanCircuit.multiplierStep bit d) c).chain wiring).1.ramWords := by
  induction bits generalizing c with
  | nil => exact List.prefix_refl _
  | cons bit bits ih =>
    apply List.IsPrefix.trans (l₂ := (base.splice (BooleanCircuit.multiplierStep bit c).chain wiring).1.ramWords)
    · rw [GateChain.splice_multiplierStep_ramWords,List.append_assoc]
      exact List.prefix_append _ _
    · exact ih _

theorem GateChain.splice_multiplierStep_ramWords_length {m n B : ℕ} (base : GateChain m n)
    (c : BooleanCircuit B B) (wiring : Fin B → Fin n) (bit : Bool) :
    (base.splice (BooleanCircuit.multiplierStep bit c).chain wiring).1.ramWords.length =
      (base.splice c.chain wiring).1.ramWords.length+3+(if bit then 48*B else 0) := by
  simp only [GateChain.ramWords_length,GateChain.splice_gateCount]
  change 3*(base.gateCount+(BooleanCircuit.multiplierStep bit c).gateCount)=
    3*(base.gateCount+c.gateCount)+3+(if bit then 48*B else 0)
  rw [BooleanCircuit.multiplierStep_gateCount]
  cases bit <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega

theorem GateChain.splice_multiplier_foldl_prefix_get {m n B : ℕ} (base : GateChain m n)
    (c : BooleanCircuit B B) (wiring : Fin B → Fin n) (bits : List Bool)
    (i : ℕ) (hi : i<(base.splice c.chain wiring).1.ramWords.length) :
    (base.splice (bits.foldl (fun d bit => BooleanCircuit.multiplierStep bit d) c).chain wiring).1.ramWords[i]? =
      (base.splice c.chain wiring).1.ramWords[i]? := by
  rw [List.getElem?_eq_getElem hi]
  exact (List.prefix_iff_getElem?.mp (base.splice_multiplier_foldl_prefix c wiring bits)) i hi

end Autoformalization.ReLUQuadrature
