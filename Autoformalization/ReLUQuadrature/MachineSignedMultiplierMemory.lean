module

public import Autoformalization.ReLUQuadrature.MachineSignedMultiplierSteps

/-! Actual signed multiplier frames, execution fuel and source-facing result fields. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def unsignedMultiplierFuel (B a : ℕ) : ℕ :=
  13*a.bits.length+13+(5*B+16+constantMultiplierLoopFuel B a.bits.reverse)
def signedMultiplierFuel (B : ℕ) (z : ℤ) : ℕ :=
  unsignedMultiplierFuel B z.natAbs+5+
    (if z<0 then 213*B+57+(if B=0 then 1 else 4) else 0)

theorem unsignedMultiplierFuel_le (B a : ℕ) :
    unsignedMultiplierFuel B a ≤ 400*(B+1)*(a.bits.length+1) := by
  have h := constantMultiplierLoopFuel_le B a.bits.reverse
  simp only [List.length_reverse] at h
  unfold unsignedMultiplierFuel
  nlinarith only [h,Nat.zero_le (B*a.bits.length)]

theorem signedMultiplierInitResult_memory (s : MachineState) (i : ℕ)
    (hi : i < 4 ∨ 32 ≤ i) : (signedMultiplierInitResult s).memory i=s.memory i := by
  simp [signedMultiplierInitResult,MachineState.write,show i≠18 by omega,show i≠22 by omega]
theorem signedMultiplierSignResult_memory (s : MachineState) (i : ℕ)
    (hi : i < 4 ∨ 32 ≤ i) : (signedMultiplierSignResult s).memory i=s.memory i := by
  simp [signedMultiplierSignResult,MachineState.write,show i≠24 by omega]
theorem signedMultiplierPrepareResult_memory (s : MachineState) (i : ℕ)
    (hi : i < 4 ∨ 32 ≤ i) : (signedMultiplierPrepareResult s).memory i=s.memory i := by
  simp [signedMultiplierPrepareResult,MachineState.write,show i≠19 by omega,
    show i≠23 by omega,show i≠30 by omega,show i≠31 by omega]
theorem signedMultiplierFinishResult_memory (s : MachineState) (i : ℕ)
    (hi : i < 4 ∨ 32 ≤ i) : (signedMultiplierFinishResult s).memory i=s.memory i := by
  simp [signedMultiplierFinishResult,MachineState.write,show i≠23 by omega]

theorem signedMultiplier_unsigned_frame (i : ℕ) (hi : i < 4 ∨ 32 ≤ i) :
    i∉unsignedMultiplierScratch := by
  simp only [unsignedMultiplierScratch,constantMultiplierScratch,multiplierScratch,
    List.mem_cons,List.not_mem_nil,or_false,not_or]
  omega

theorem signedMultiplier_negate_frame (i : ℕ) (hi : i < 4 ∨ 32 ≤ i) :
    i∉negateScratch := by
  simp only [negateScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
  omega

theorem signedMultiplier_gateCount (B : ℕ) (z : ℤ) :
    (BooleanCircuit.signedMultiplier B z).gateCount=
      (BooleanCircuit.constantMultiplier B z.natAbs.bits).gateCount+
        (if z<0 then 17*B+3 else 0) := by
  by_cases hz : z<0
  · rw [BooleanCircuit.signedMultiplier,ite_eq_left hz,BooleanCircuit.compose_gateCount,
      BooleanCircuit.negateWord_gateCount,ite_eq_left hz]
  · rw [BooleanCircuit.signedMultiplier,ite_eq_right hz,ite_eq_right hz,Nat.add_zero]

/-- Every field follows the actual prefix; this is a result bundle, never an execution premise. -/
structure SignedMultiplierPost {m n B : ℕ} (before after : MachineState)
    (base : GateChain m n) (wiring : Fin B → Fin n) (z : ℤ) (P L T O NT NU A G : ℕ) : Prop where
  pc_eq : after.pc=553
  halted_eq : after.halted=false
  wire_eq : after.memory 8=n+(BooleanCircuit.signedMultiplier B z).gateCount
  pointer_eq : after.memory 12=G+3*(BooleanCircuit.signedMultiplier B z).gateCount
  current_pointer_eq : after.memory 23=
    if z<0 then NU+B else (multiplierTables z.natAbs.bits.reverse T O).1
  width_eq : after.memory 20=B
  records_eq : ∀ i, i<3*(BooleanCircuit.signedMultiplier B z).gateCount →
    (base.splice (BooleanCircuit.signedMultiplier B z).chain wiring).1.ramWords[base.ramWords.length+i]? =
      some (after.memory (G+i))
  outputs_eq : ∀ i : Fin B, after.memory (after.memory 23+i.val)=
    ((base.splice (BooleanCircuit.signedMultiplier B z).chain wiring).2
      ((BooleanCircuit.signedMultiplier B z).outputs i)).val
  input_table_eq : ∀ i : Fin B, after.memory (L+i.val)=(wiring i).val
  headers_eq : ∀ i : Fin 4, after.memory i.val=before.memory i.val
  parameter_sign_eq : after.memory P=before.memory P
  parameter_magnitude_eq : after.memory (P+1)=before.memory (P+1)
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, (i < 4 ∨ 32 ≤ i) →
    (i<G ∨ G+3*(BooleanCircuit.signedMultiplier B z).gateCount ≤ i) →
    (i<T ∨ T+B ≤ i) → (i<O ∨ O+B ≤ i) → (i<NT ∨ NT+B ≤ i) →
    (i<NU ∨ NU+2*B ≤ i) → (i<A ∨ A+z.natAbs.bits.length ≤ i) → after.memory i=before.memory i

/-- Actual magnitude work fits the source precision budget; no magnitude-address cap is used. -/
theorem signedMultiplier_coefficient_work_le {p : ℕ+} (a : Coefficient p) (B cap : ℕ) (hpB : (p : ℕ) ≤ B) :
    3000*wordLength a.val.natAbs^2+
      200000*(B+1)*(a.val.natAbs.bits.length+1)*wordLength cap ≤
        2000000*(B*(p : ℕ))*wordLength cap := by
  have hp := p.pos
  have hB : 0 < B := hp.trans_le hpB
  have hmag := coefficient_magnitude_work_le a B cap hpB
  have hbits := a.bits_length_le
  have hprod := Nat.mul_le_mul (show B+1 ≤ 2*B by omega)
    (show a.val.natAbs.bits.length+1 ≤ 3*(p : ℕ) by omega)
  have hscaled := Nat.mul_le_mul_right (wordLength cap) hprod
  nlinarith only [hmag,hscaled,Nat.zero_le ((a.val.natAbs.bits.length+1)*wordLength cap),
    Nat.zero_le (B*(p : ℕ)*wordLength cap)]

end Autoformalization.ReLUQuadrature
