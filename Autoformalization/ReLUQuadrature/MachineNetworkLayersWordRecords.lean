module

public import Autoformalization.ReLUQuadrature.MachineNetworkLayersRecords

/-! Flat literal source records and numeric ports used by the actual layer traversal invariant. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- The three physical words of every literal splice record, in original gate order. -/
def GateChain.spliceWords {m n : ℕ} (chain : GateChain m n) (N : ℕ)
    (wiring : Fin m → ℕ) : List ℕ :=
  (chain.spliceRecords N wiring).flatMap GateRecord.words

theorem GateChain.spliceWords_length {m n : ℕ} (chain : GateChain m n)
    (N : ℕ) (wiring : Fin m → ℕ) :
    (chain.spliceWords N wiring).length=3*chain.gateCount := by
  induction chain with
  | inputs => rfl
  | append prior gate ih =>
    simp only [spliceWords,spliceRecords,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_append,GateRecord.words_length,gateCount]
    change (prior.spliceWords N wiring).length+3=3*(prior.gateCount+1)
    omega

/-- These are the original typed splice's exact RAM words, not an alternative circuit. -/
theorem GateChain.splice_ramWords_eq {m n k l : ℕ} (base : GateChain m n)
    (chain : GateChain k l) (wiring : Fin k → Fin n) :
    (base.splice chain wiring).1.ramWords=
      base.ramWords++chain.spliceWords n (fun i => (wiring i).val) := by
  simp only [ramWords,splice_records,List.flatMap_append,spliceWords]

theorem GateChain.inputs_splice_ramWords {m n k : ℕ} (chain : GateChain m n)
    (wiring : Fin m → Fin k) :
    ((GateChain.inputs : GateChain k k).splice chain wiring).1.ramWords=
      chain.spliceWords k (fun i => (wiring i).val) := by
  rw [splice_ramWords_eq]
  rfl

theorem Layers.output_circuit_spliceWords {p n : ℕ+} (layer : Layer p n 1)
    (f q B N : ℕ) (wiring : Fin ((n : ℕ)*B) → ℕ) :
    ((Layers.output layer).circuit f q B).chain.spliceWords N wiring=
      (layer.circuit q B).chain.spliceWords N wiring := by
  simp only [GateChain.spliceWords,Layers.output_circuit_spliceRecords]

theorem Layers.hidden_circuit_spliceWords {p n width : ℕ+} (layer : Layer p n width)
    (rest : Layers p width) (f q B N : ℕ) (wiring : Fin ((n : ℕ)*B) → ℕ) :
    ((Layers.hidden width layer rest).circuit f q B).chain.spliceWords N wiring=
      (layer.circuit q B).chain.spliceWords N wiring ++
      (BooleanCircuit.reluBatch width B).chain.spliceWords (N+(layer.circuit q B).gateCount)
        (networkAffineRefs layer q B N wiring) ++
      (rest.circuit f (q+f) B).chain.spliceWords
        (N+(layer.circuit q B).gateCount+(BooleanCircuit.reluBatch width B).gateCount)
        (networkReluRefs layer q B N wiring) := by
  simp only [GateChain.spliceWords,Layers.hidden_circuit_spliceRecords,List.flatMap_append]

/-- Word-indexed output observations cover every literal flattened output position. -/
theorem memory_words_of_wordWire {n B : ℕ} (memory : ℕ → ℕ) (O : ℕ)
    (outputs : Fin (n*B) → ℕ)
    (h : ∀ i : Fin n, ∀ j : Fin B,
      memory (O+i.val*B+j.val)=outputs (BooleanCircuit.wordWire i j)) :
    ∀ k : Fin (n*B), memory (O+k.val)=outputs k := by
  intro k
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin B ≃ Fin (n*B)).surjective k
  change memory (O+(j.val+B*i.val))=outputs (BooleanCircuit.wordWire i j)
  simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.mul_comm] using h i j

end Autoformalization.ReLUQuadrature
