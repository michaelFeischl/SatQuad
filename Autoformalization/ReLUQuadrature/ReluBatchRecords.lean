module

public import Autoformalization.ReLUQuadrature.LayerGateRecords
public import Autoformalization.ReLUQuadrature.MachineReluMask
public import Autoformalization.ReLUQuadrature.SumGateRecords

/-! Exact indexed gate blocks for a forward batch of source ReLU word circuits. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature
namespace BooleanCircuit

theorem batchGatePrefix_uniform {m B n : ℕ} (circuits : Fin n → BooleanCircuit m B) (g : ℕ)
    (hg : ∀ i, (circuits i).gateCount=g) (i : Fin n) :
    batchGatePrefix circuits i=i.val*g := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [batchGatePrefix]
    · simp only [batchGatePrefix,Fin.cases_succ,hg,ih (fun a => circuits a.succ) (fun a => hg a.succ),Fin.val_succ]
      ring

theorem reluMask_gateCount_eq (B : ℕ) : (reluMask B).gateCount=if B=0 then 0 else B+1 := by
  cases B with
  | zero => rfl
  | succ B => simp [reluMask,compose_gateCount,parallelGates_gateCount,signStage_gateCount]; omega

theorem reluBatch_gateCount_eq (n B : ℕ) :
    (reluBatch n B).gateCount=n*(if B=0 then 0 else B+1) := by
  rw [reluBatch,batch_gateCount]
  simp [compose_gateCount,project_gateCount,reluMask_gateCount_eq]

theorem reluBatch_prefix (n B : ℕ) (i : Fin n) :
    batchGatePrefix (fun a : Fin n => (reluMask B).compose (project (wordWire a))) i=
      i.val*(if B=0 then 0 else B+1) := by
  apply batchGatePrefix_uniform
  intro j
  simp only [compose_gateCount,project_gateCount,Nat.zero_add,reluMask_gateCount_eq]

theorem reluMask_spliceRecords_words (B N : ℕ) (inputs : Fin B → ℕ) :
    ((reluMask B).chain.spliceRecords N inputs).flatMap GateRecord.words=reluMaskWordRecords B N inputs := by
  cases B with
  | zero => rfl
  | succ B =>
    rw [reluMask_succ_spliceRecords]
    simp [reluMaskWordRecords,andWordRecords,GateRecord.words]

end BooleanCircuit

/-- Literal successive word blocks, each shifted by the source ReLU gate count. -/
def reluBatchWordRecords (n B N : ℕ) (inputs : Fin (n*B) → ℕ) : List ℕ :=
  (List.ofFn fun i : Fin n => reluMaskWordRecords B
    (N+i.val*(if B=0 then 0 else B+1)) (fun j => inputs (BooleanCircuit.wordWire i j))).flatten

theorem reluMaskWordRecords_length (B N : ℕ) (inputs : Fin B → ℕ) :
    (reluMaskWordRecords B N inputs).length=3*(if B=0 then 0 else B+1) := by
  cases B with
  | zero => rfl
  | succ B => simp [reluMaskWordRecords,andWordRecords_length]; omega

theorem reluBatchWordRecords_zero (B N : ℕ) (inputs : Fin (0*B) → ℕ) :
    reluBatchWordRecords 0 B N inputs=[] := rfl

theorem reluBatchWordRecords_succ (n B N : ℕ) (inputs : Fin ((n+1)*B) → ℕ) :
    reluBatchWordRecords (n+1) B N inputs=
      reluMaskWordRecords B N (fun j => inputs (BooleanCircuit.wordWire 0 j))++
      reluBatchWordRecords n B (N+(if B=0 then 0 else B+1))
        (fun i => inputs (BooleanCircuit.tailWordWiring n B i)) := by
  simp only [reluBatchWordRecords,List.ofFn_succ,List.flatten_cons,Fin.val_zero,Nat.zero_mul,Nat.add_zero]
  congr 1
  congr 1
  apply congrArg List.ofFn
  funext i
  simp only [BooleanCircuit.tailWordWiring,BooleanCircuit.wordWire,Equiv.symm_apply_apply,Fin.val_succ]
  congr 1
  ring

theorem reluBatchWordRecords_length (n B N : ℕ) (inputs : Fin (n*B) → ℕ) :
    (reluBatchWordRecords n B N inputs).length=n*(3*(if B=0 then 0 else B+1)) := by
  induction n generalizing N with
  | zero => simp [reluBatchWordRecords_zero]
  | succ n ih =>
    rw [reluBatchWordRecords_succ,List.length_append,reluMaskWordRecords_length,ih]
    ring

/-- The literal source batch emits precisely the forward RAM-word blocks above. -/
theorem GateChain.splice_reluBatch_ramWords {P N : ℕ} (base : GateChain P N)
    (n B : ℕ) (wiring : Fin (n*B) → Fin N) :
    (base.splice (BooleanCircuit.reluBatch n B).chain wiring).1.ramWords=
      base.ramWords++reluBatchWordRecords n B N (fun i => (wiring i).val) := by
  unfold GateChain.ramWords
  rw [GateChain.splice_records,List.flatMap_append,BooleanCircuit.reluBatch_spliceRecords]
  congr 1
  rw [List.flatten_eq_flatMap,List.flatMap_assoc]
  simp only [BooleanCircuit.reluBatch_prefix,reluBatchWordRecords,List.flatMap_def,List.map_ofFn,Function.comp_def]
  congr 1
  apply congrArg List.ofFn
  funext i
  exact BooleanCircuit.reluMask_spliceRecords_words B _ _

/-- Positive-width ReLU outputs are consecutive references after each word's sign gate. -/
theorem GateChain.splice_reluBatch_succ_output {P N : ℕ} (base : GateChain P N)
    (n B : ℕ) (wiring : Fin (n*(B+1)) → Fin N) (i : Fin n) (j : Fin (B+1)) :
    ((base.splice (BooleanCircuit.reluBatch n (B+1)).chain wiring).2
      ((BooleanCircuit.reluBatch n (B+1)).outputs (BooleanCircuit.wordWire i j))).val=
      N+i.val*(B+2)+1+j.val := by
  rw [GateChain.splice_wire_val,BooleanCircuit.reluBatch_output_index,BooleanCircuit.reluBatch_prefix,
    BooleanCircuit.reluMask_succ_output_index]
  simp

end Autoformalization.ReLUQuadrature
