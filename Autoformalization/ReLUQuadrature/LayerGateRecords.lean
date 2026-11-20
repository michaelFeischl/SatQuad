module

public import Autoformalization.ReLUQuadrature.BatchGateRecords
public import Autoformalization.ReLUQuadrature.NetworkCircuit
public import Autoformalization.ReLUQuadrature.SumGateRecords

/-! Exact bias-first terms, forward affine rows and subsequent whole-layer ReLU records. -/

public section
namespace Autoformalization.ReLUQuadrature
namespace Layer
open BooleanCircuit

/-- The first term is the actual two-gate shifted signed bias constant. -/
theorem neuronTerms_zero {p n m : ℕ+} (A : Layer p n m) (q B : ℕ) (i : Fin (m : ℕ)) :
    A.neuronTerms q B i 0 = constBits ((n : ℕ)*B) B
      (signedBits B ((A.bias i).val*(2 : ℤ)^q)) := rfl

/-- Weight j follows the bias and reads exactly original input word j. -/
theorem neuronTerms_succ {p n m : ℕ+} (A : Layer p n m) (q B : ℕ)
    (i : Fin (m : ℕ)) (j : Fin (n : ℕ)) :
    A.neuronTerms q B i j.succ =
      (signedMultiplier B (A.weight i j).val).compose (project (wordWire j)) := rfl

theorem neuronTerms_zero_spliceRecords {p n m : ℕ+} (A : Layer p n m) (q B N : ℕ)
    (i : Fin (m : ℕ)) (wiring : Fin ((n : ℕ)*B) → ℕ) :
    (A.neuronTerms q B i 0).chain.spliceRecords N wiring = [⟨0,0,0⟩,⟨0,1,0⟩] := rfl

theorem neuronTerms_zero_output_index {p n m : ℕ+} (A : Layer p n m) (q B N : ℕ)
    (i : Fin (m : ℕ)) (wiring : Fin ((n : ℕ)*B) → ℕ) (j : Fin B) :
    spliceWireIndex ((n : ℕ)*B) N wiring ((A.neuronTerms q B i 0).outputs j).val =
      N+(signedBits B ((A.bias i).val*(2 : ℤ)^q) j).toNat :=
  constBits_output_index _ B N _ wiring j

theorem neuronTerms_succ_spliceRecords {p n m : ℕ+} (A : Layer p n m) (q B N : ℕ)
    (i : Fin (m : ℕ)) (j : Fin (n : ℕ)) (wiring : Fin ((n : ℕ)*B) → ℕ) :
    (A.neuronTerms q B i j.succ).chain.spliceRecords N wiring =
      (signedMultiplier B (A.weight i j).val).chain.spliceRecords N (fun a => wiring (wordWire j a)) :=
  compose_project_spliceRecords _ _ N wiring

theorem neuronTerms_succ_output_index {p n m : ℕ+} (A : Layer p n m) (q B N : ℕ)
    (i : Fin (m : ℕ)) (j : Fin (n : ℕ)) (wiring : Fin ((n : ℕ)*B) → ℕ) (a : Fin B) :
    spliceWireIndex ((n : ℕ)*B) N wiring ((A.neuronTerms q B i j.succ).outputs a).val =
      spliceWireIndex B N (fun b => wiring (wordWire j b))
        ((signedMultiplier B (A.weight i j).val).outputs a).val :=
  compose_project_output_index _ _ N wiring a

/-- Physical term order is two bias gates followed by weights in increasing source index. -/
theorem neuronTerms_batch_spliceRecords {p n m : ℕ+} (A : Layer p n m) (q B N : ℕ)
    (i : Fin (m : ℕ)) (wiring : Fin ((n : ℕ)*B) → ℕ) :
    (batch ((n : ℕ)*B) B ((n : ℕ)+1) (A.neuronTerms q B i)).chain.spliceRecords N wiring =
      [⟨0,0,0⟩,⟨0,1,0⟩] ++
      (batch ((n : ℕ)*B) B n (fun j =>
        (signedMultiplier B (A.weight i j).val).compose (project (wordWire j)))).chain.spliceRecords
          (N+2) wiring := by
  rw [batch_cons_spliceRecords,neuronTerms_zero_spliceRecords]
  rfl

/-- All actual terms are emitted before the source tail-first word-sum circuit. -/
theorem neuronCircuit_spliceRecords {p n m : ℕ+} (A : Layer p n m) (q B N : ℕ)
    (i : Fin (m : ℕ)) (wiring : Fin ((n : ℕ)*B) → ℕ) :
    (A.neuronCircuit q B i).chain.spliceRecords N wiring =
      (batch ((n : ℕ)*B) B ((n : ℕ)+1) (A.neuronTerms q B i)).chain.spliceRecords N wiring ++
      (sumWords ((n : ℕ)+1) B).chain.spliceRecords
        (N+(batch ((n : ℕ)*B) B ((n : ℕ)+1) (A.neuronTerms q B i)).gateCount)
        (fun j => spliceWireIndex ((n : ℕ)*B) N wiring
          ((batch ((n : ℕ)*B) B ((n : ℕ)+1) (A.neuronTerms q B i)).outputs j).val) :=
  compose_spliceRecords _ _ N wiring

/-- Affine rows are generated forward; no ReLU gate is interleaved with them. -/
theorem circuit_spliceRecords {p n m : ℕ+} (A : Layer p n m) (q B N : ℕ)
    (wiring : Fin ((n : ℕ)*B) → ℕ) :
    (A.circuit q B).chain.spliceRecords N wiring =
      (List.ofFn (fun i => (A.neuronCircuit q B i).chain.spliceRecords
        (N+batchGatePrefix (A.neuronCircuit q B) i) wiring)).flatten :=
  batch_spliceRecords _ B m N (A.neuronCircuit q B) wiring

theorem circuit_output_index {p n m : ℕ+} (A : Layer p n m) (q B N : ℕ)
    (wiring : Fin ((n : ℕ)*B) → ℕ) (i : Fin (m : ℕ)) (j : Fin B) :
    spliceWireIndex ((n : ℕ)*B) N wiring ((A.circuit q B).outputs (wordWire i j)).val =
      spliceWireIndex ((n : ℕ)*B) (N+batchGatePrefix (A.neuronCircuit q B) i)
        wiring ((A.neuronCircuit q B i).outputs j).val :=
  batch_output_index _ B m N (A.neuronCircuit q B) wiring i j

/-- A hidden stage first emits every affine row, then the complete ReLU word batch. -/
theorem relu_circuit_spliceRecords {p n m : ℕ+} (A : Layer p n m) (q B N : ℕ)
    (wiring : Fin ((n : ℕ)*B) → ℕ) :
    ((reluBatch m B).compose (A.circuit q B)).chain.spliceRecords N wiring =
      (A.circuit q B).chain.spliceRecords N wiring ++
      (reluBatch m B).chain.spliceRecords (N+(A.circuit q B).gateCount)
        (fun j => spliceWireIndex ((n : ℕ)*B) N wiring ((A.circuit q B).outputs j).val) :=
  compose_spliceRecords _ _ N wiring

end Layer
namespace BooleanCircuit

/-- ReLU batch records are forward word blocks, each reading its original affine output word. -/
theorem reluBatch_spliceRecords (n B N : ℕ) (wiring : Fin (n*B) → ℕ) :
    (reluBatch n B).chain.spliceRecords N wiring =
      (List.ofFn (fun i => (reluMask B).chain.spliceRecords
        (N+batchGatePrefix (fun j : Fin n => (reluMask B).compose (project (wordWire j))) i)
        (fun a => wiring (wordWire i a)))).flatten := by
  rw [reluBatch,batch_spliceRecords]
  simp only [compose_project_spliceRecords]

theorem reluBatch_output_index (n B N : ℕ) (wiring : Fin (n*B) → ℕ) (i : Fin n) (j : Fin B) :
    spliceWireIndex (n*B) N wiring ((reluBatch n B).outputs (wordWire i j)).val =
      spliceWireIndex B
        (N+batchGatePrefix (fun a : Fin n => (reluMask B).compose (project (wordWire a))) i)
        (fun a => wiring (wordWire i a)) ((reluMask B).outputs j).val := by
  rw [reluBatch,batch_output_index,compose_project_output_index]

end BooleanCircuit
namespace GateChain
open BooleanCircuit

/-- The actual term-batch splice starts with the literal shifted-bias constant RAM. -/
theorem splice_neuronTerms_batch_ramWords {a N : ℕ} (base : GateChain a N)
    {p n m : ℕ+} (A : Layer p n m) (q B : ℕ) (i : Fin (m : ℕ))
    (wiring : Fin ((n : ℕ)*B) → Fin N) :
    (base.splice (batch ((n : ℕ)*B) B ((n : ℕ)+1) (A.neuronTerms q B i)).chain wiring).1.ramWords =
      base.ramWords ++ [0,0,0,0,1,0] ++
      ((batch ((n : ℕ)*B) B n (fun j =>
        (signedMultiplier B (A.weight i j).val).compose (project (wordWire j)))).chain.spliceRecords
          (N+2) (fun j => (wiring j).val)).flatMap GateRecord.words := by
  unfold ramWords
  rw [splice_records,Layer.neuronTerms_batch_spliceRecords,List.flatMap_append,List.flatMap_append]
  exact (List.append_assoc _ _ _).symm

theorem splice_neuronTerms_batch_bias_output {a N : ℕ} (base : GateChain a N)
    {p n m : ℕ+} (A : Layer p n m) (q B : ℕ) (i : Fin (m : ℕ))
    (wiring : Fin ((n : ℕ)*B) → Fin N) (j : Fin B) :
    ((base.splice (batch ((n : ℕ)*B) B ((n : ℕ)+1) (A.neuronTerms q B i)).chain wiring).2
      ((batch ((n : ℕ)*B) B ((n : ℕ)+1) (A.neuronTerms q B i)).outputs (wordWire 0 j))).val =
      N+(signedBits B ((A.bias i).val*(2 : ℤ)^q) j).toNat := by
  rw [splice_wire_val,batch_output_index_zero,Layer.neuronTerms_zero_output_index]

theorem splice_neuronTerms_weight_ramWords {a N : ℕ} (base : GateChain a N)
    {p n m : ℕ+} (A : Layer p n m) (q B : ℕ) (i : Fin (m : ℕ)) (j : Fin (n : ℕ))
    (wiring : Fin ((n : ℕ)*B) → Fin N) :
    (base.splice (A.neuronTerms q B i j.succ).chain wiring).1.ramWords =
      (base.splice (signedMultiplier B (A.weight i j).val).chain (fun b => wiring (wordWire j b))).1.ramWords := by
  unfold ramWords
  rw [splice_records,Layer.neuronTerms_succ_spliceRecords,splice_records]

theorem splice_neuronTerms_weight_output {a N : ℕ} (base : GateChain a N)
    {p n m : ℕ+} (A : Layer p n m) (q B : ℕ) (i : Fin (m : ℕ)) (j : Fin (n : ℕ))
    (wiring : Fin ((n : ℕ)*B) → Fin N) (b : Fin B) :
    ((base.splice (A.neuronTerms q B i j.succ).chain wiring).2
      ((A.neuronTerms q B i j.succ).outputs b)).val =
      ((base.splice (signedMultiplier B (A.weight i j).val).chain
        (fun c => wiring (wordWire j c))).2 ((signedMultiplier B (A.weight i j).val).outputs b)).val := by
  simp_rw [splice_wire_val]
  exact A.neuronTerms_succ_output_index q B N i j _ b

/-- Source neuron assembly consumes the actual generated term ports and then appends the real sum. -/
theorem splice_neuronCircuit_ramWords {a N : ℕ} (base : GateChain a N)
    {p n m : ℕ+} (A : Layer p n m) (q B : ℕ) (i : Fin (m : ℕ))
    (wiring : Fin ((n : ℕ)*B) → Fin N) :
    (base.splice (A.neuronCircuit q B i).chain wiring).1.ramWords =
      (base.splice (batch ((n : ℕ)*B) B ((n : ℕ)+1) (A.neuronTerms q B i)).chain wiring).1.ramWords ++
      ((sumWords ((n : ℕ)+1) B).chain.spliceRecords
        (N+(batch ((n : ℕ)*B) B ((n : ℕ)+1) (A.neuronTerms q B i)).gateCount)
        (fun j => ((base.splice (batch ((n : ℕ)*B) B ((n : ℕ)+1) (A.neuronTerms q B i)).chain wiring).2
          ((batch ((n : ℕ)*B) B ((n : ℕ)+1) (A.neuronTerms q B i)).outputs j)).val)).flatMap GateRecord.words :=
  splice_compose_ramWords base _ _ wiring

/-- The neuron output is the port returned by the real sum appended to the real term batch. -/
theorem splice_neuronCircuit_output {a N : ℕ} (base : GateChain a N)
    {p n m : ℕ+} (A : Layer p n m) (q B : ℕ) (i : Fin (m : ℕ))
    (wiring : Fin ((n : ℕ)*B) → Fin N) (j : Fin B) :
    ((base.splice (A.neuronCircuit q B i).chain wiring).2 ((A.neuronCircuit q B i).outputs j)).val =
      (((base.splice (batch ((n : ℕ)*B) B ((n : ℕ)+1) (A.neuronTerms q B i)).chain wiring).1.splice
        (sumWords ((n : ℕ)+1) B).chain
        (fun k => (base.splice (batch ((n : ℕ)*B) B ((n : ℕ)+1) (A.neuronTerms q B i)).chain wiring).2
          ((batch ((n : ℕ)*B) B ((n : ℕ)+1) (A.neuronTerms q B i)).outputs k))).2
        ((sumWords ((n : ℕ)+1) B).outputs j)).val :=
  splice_compose_output base _ _ wiring j

theorem splice_layerCircuit_ramWords {a N : ℕ} (base : GateChain a N)
    {p n m : ℕ+} (A : Layer p n m) (q B : ℕ) (wiring : Fin ((n : ℕ)*B) → Fin N) :
    (base.splice (A.circuit q B).chain wiring).1.ramWords = base.ramWords ++
      ((List.ofFn (fun i => (A.neuronCircuit q B i).chain.spliceRecords
        (N+batchGatePrefix (A.neuronCircuit q B) i) (fun j => (wiring j).val))).flatten).flatMap GateRecord.words :=
  splice_batch_ramWords base (A.neuronCircuit q B) wiring

theorem splice_layerCircuit_output {a N : ℕ} (base : GateChain a N)
    {p n m : ℕ+} (A : Layer p n m) (q B : ℕ) (wiring : Fin ((n : ℕ)*B) → Fin N)
    (i : Fin (m : ℕ)) (j : Fin B) :
    ((base.splice (A.circuit q B).chain wiring).2 ((A.circuit q B).outputs (wordWire i j))).val =
      spliceWireIndex ((n : ℕ)*B) (N+batchGatePrefix (A.neuronCircuit q B) i)
        (fun b => (wiring b).val) ((A.neuronCircuit q B i).outputs j).val :=
  splice_batch_output base (A.neuronCircuit q B) wiring i j

/-- Hidden-layer activation is appended after the complete affine-row source splice. -/
theorem splice_layerRelu_ramWords {a N : ℕ} (base : GateChain a N)
    {p n m : ℕ+} (A : Layer p n m) (q B : ℕ) (wiring : Fin ((n : ℕ)*B) → Fin N) :
    (base.splice ((reluBatch m B).compose (A.circuit q B)).chain wiring).1.ramWords =
      (base.splice (A.circuit q B).chain wiring).1.ramWords ++
      ((reluBatch m B).chain.spliceRecords (N+(A.circuit q B).gateCount)
        (fun j => ((base.splice (A.circuit q B).chain wiring).2 ((A.circuit q B).outputs j)).val)).flatMap
          GateRecord.words := splice_compose_ramWords base _ _ wiring

theorem splice_layerRelu_output {a N : ℕ} (base : GateChain a N)
    {p n m : ℕ+} (A : Layer p n m) (q B : ℕ) (wiring : Fin ((n : ℕ)*B) → Fin N)
    (i : Fin ((m : ℕ)*B)) :
    ((base.splice ((reluBatch m B).compose (A.circuit q B)).chain wiring).2
      (((reluBatch m B).compose (A.circuit q B)).outputs i)).val =
      (((base.splice (A.circuit q B).chain wiring).1.splice (reluBatch m B).chain
        (fun j => (base.splice (A.circuit q B).chain wiring).2 ((A.circuit q B).outputs j))).2
        ((reluBatch m B).outputs i)).val := splice_compose_output base _ _ wiring i

end GateChain
end Autoformalization.ReLUQuadrature
