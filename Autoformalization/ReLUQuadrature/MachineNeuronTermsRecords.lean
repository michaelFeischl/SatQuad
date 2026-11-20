module

public import Autoformalization.ReLUQuadrature.MachineNeuronTermsCoefficient

/-! Forward signed-product records and ports, identified with the existing source batch. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def neuronWeightsGateCount (B : ℕ) {n : ℕ} (coefficients : Fin n → ℤ) : ℕ :=
  ∑ i, (BooleanCircuit.signedMultiplier B (coefficients i)).gateCount

def neuronWeightsRecords (B : ℕ) : {n : ℕ} → ℕ → (Fin n → ℤ) → (Fin n → Fin B → ℕ) → List ℕ
  | 0,_,_,_ => []
  | n+1,N,coefficients,refs =>
    ((BooleanCircuit.signedMultiplier B (coefficients 0)).chain.spliceRecords N (refs 0)).flatMap GateRecord.words ++
    neuronWeightsRecords B (N+(BooleanCircuit.signedMultiplier B (coefficients 0)).gateCount)
      (fun i : Fin n => coefficients i.succ) (fun i => refs i.succ)

def neuronWeightsOutput (B : ℕ) : {n : ℕ} → ℕ → (Fin n → ℤ) → (Fin n → Fin B → ℕ) → Fin n → Fin B → ℕ
  | 0,_,_,_,i => i.elim0
  | n+1,N,coefficients,refs,i => Fin.cases
    (fun j => spliceWireIndex B N (refs 0) ((BooleanCircuit.signedMultiplier B (coefficients 0)).outputs j).val)
    (fun i => neuronWeightsOutput B (N+(BooleanCircuit.signedMultiplier B (coefficients 0)).gateCount)
      (fun a : Fin n => coefficients a.succ) (fun a => refs a.succ) i) i

def neuronWeightsFuel (B : ℕ) {n : ℕ} (coefficients : Fin n → ℤ) : ℕ :=
  ∑ i, (signedMultiplierFuel B (coefficients i)+7*B+59)
def neuronWeightsWork (B cap : ℕ) {n : ℕ} (coefficients : Fin n → ℤ) : ℕ :=
  ∑ i, (3000*wordLength (coefficients i).natAbs^2+
    200000*(B+1)*((coefficients i).natAbs.bits.length+1)*wordLength cap+
    21*signedMultiplierFuel B (coefficients i)+7000*(B+1)*wordLength cap)

theorem neuronWeightsGateCount_cons (B n : ℕ) (coefficients : Fin (n+1) → ℤ) :
    neuronWeightsGateCount B coefficients=(BooleanCircuit.signedMultiplier B (coefficients 0)).gateCount+
      neuronWeightsGateCount B (fun i : Fin n => coefficients i.succ) := by
  exact Fin.sum_univ_succ _

theorem neuronWeightsFuel_cons (B n : ℕ) (coefficients : Fin (n+1) → ℤ) :
    neuronWeightsFuel B coefficients=signedMultiplierFuel B (coefficients 0)+7*B+59+
      neuronWeightsFuel B (fun i : Fin n => coefficients i.succ) := by
  exact Fin.sum_univ_succ _

theorem neuronWeightsWork_cons (B cap n : ℕ) (coefficients : Fin (n+1) → ℤ) :
    neuronWeightsWork B cap coefficients=
      3000*wordLength (coefficients 0).natAbs^2+
      200000*(B+1)*((coefficients 0).natAbs.bits.length+1)*wordLength cap+
      21*signedMultiplierFuel B (coefficients 0)+7000*(B+1)*wordLength cap+
      neuronWeightsWork B cap (fun i : Fin n => coefficients i.succ) := by
  exact Fin.sum_univ_succ _

theorem spliceRecords_words_length {k l : ℕ} (chain : GateChain k l) (N : ℕ) (refs : Fin k → ℕ) :
    ((chain.spliceRecords N refs).flatMap GateRecord.words).length=3*chain.gateCount := by
  simp only [List.length_flatMap,GateRecord.words_length,List.map_const',List.sum_replicate,
    GateChain.spliceRecords_length,smul_eq_mul,Nat.mul_comm]

theorem neuronWeightsRecords_length (B : ℕ) {n : ℕ} (N : ℕ) (coefficients : Fin n → ℤ)
    (refs : Fin n → Fin B → ℕ) :
    (neuronWeightsRecords B N coefficients refs).length=3*neuronWeightsGateCount B coefficients := by
  induction n generalizing N with
  | zero => simp [neuronWeightsRecords,neuronWeightsGateCount]
  | succ n ih =>
    rw [neuronWeightsRecords,List.length_append,spliceRecords_words_length,ih,neuronWeightsGateCount_cons,Nat.mul_add]
    rfl

/-- This computational record sequence is exactly the source's forward batch, after literal input projection. -/
theorem neuronWeightsRecords_source (I B n N : ℕ) (coefficients : Fin n → ℤ)
    (ports : Fin n → Fin B → Fin I) (wiring : Fin I → ℕ) :
    ((BooleanCircuit.batch I B n (fun i => (BooleanCircuit.signedMultiplier B (coefficients i)).compose
      (BooleanCircuit.project (ports i)))).chain.spliceRecords N wiring).flatMap GateRecord.words=
      neuronWeightsRecords B N coefficients (fun i j => wiring (ports i j)) := by
  induction n generalizing N with
  | zero => rfl
  | succ n ih =>
    rw [BooleanCircuit.batch_cons_spliceRecords,List.flatMap_append,
      BooleanCircuit.compose_project_spliceRecords,BooleanCircuit.compose_gateCount,
      BooleanCircuit.project_gateCount,Nat.zero_add,ih]
    rfl

theorem neuronWeightsOutput_source (I B n N : ℕ) (coefficients : Fin n → ℤ)
    (ports : Fin n → Fin B → Fin I) (wiring : Fin I → ℕ) (i : Fin n) (j : Fin B) :
    spliceWireIndex I N wiring
      ((BooleanCircuit.batch I B n (fun i => (BooleanCircuit.signedMultiplier B (coefficients i)).compose
        (BooleanCircuit.project (ports i)))).outputs (BooleanCircuit.wordWire i j)).val=
      neuronWeightsOutput B N coefficients (fun i j => wiring (ports i j)) i j := by
  induction n generalizing N with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun a => ?_) i
    · rw [BooleanCircuit.batch_output_index_zero,BooleanCircuit.compose_project_output_index]
      rfl
    · rw [BooleanCircuit.batch_output_index_succ,BooleanCircuit.compose_gateCount,
        BooleanCircuit.project_gateCount,Nat.zero_add,ih]
      rfl

theorem neuronWeightsGateCount_source (I B n : ℕ) (coefficients : Fin n → ℤ)
    (ports : Fin n → Fin B → Fin I) :
    (BooleanCircuit.batch I B n (fun i => (BooleanCircuit.signedMultiplier B (coefficients i)).compose
      (BooleanCircuit.project (ports i)))).gateCount=neuronWeightsGateCount B coefficients := by
  simp only [BooleanCircuit.batch_gateCount,BooleanCircuit.compose_gateCount,
    BooleanCircuit.project_gateCount,Nat.zero_add,neuronWeightsGateCount]

end Autoformalization.ReLUQuadrature
