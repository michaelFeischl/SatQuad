module

public import Autoformalization.ReLUQuadrature.SumCircuit
public import Autoformalization.ReLUQuadrature.ConstantGateRecords
public import Autoformalization.ReLUQuadrature.WordGateRecords

/-! Exact tail-first physical records of the existing finite-word sum circuit. -/

public section
namespace Autoformalization.ReLUQuadrature
namespace BooleanCircuit

/-- The source tail projection adds no physical gate and preserves the tail word order. -/
theorem sumTail_spliceRecords {n B : ℕ} (c : BooleanCircuit (n*B) B)
    (N : ℕ) (wiring : Fin ((n+1)*B) → ℕ) :
    (sumTail c).chain.spliceRecords N wiring=
      c.chain.spliceRecords N (fun i => wiring (tailWordWiring n B i)) := by
  change ((project (tailWordWiring n B)).chain.splice c.chain
    (project (tailWordWiring n B)).outputs).1.spliceRecords N wiring=_
  rw [GateChain.splice_spliceRecords]
  simp only [project,GateChain.spliceRecords,GateChain.gateCount,List.nil_append,Nat.add_zero,
    spliceWireIndex_primary]

theorem sumTail_output_index {n B : ℕ} (c : BooleanCircuit (n*B) B)
    (N : ℕ) (wiring : Fin ((n+1)*B) → ℕ) (i : Fin B) :
    spliceWireIndex ((n+1)*B) N wiring ((sumTail c).outputs i).val=
      spliceWireIndex (n*B) N (fun j => wiring (tailWordWiring n B j)) (c.outputs i).val := by
  change spliceWireIndex ((n+1)*B) N wiring
    (((project (tailWordWiring n B)).chain.splice c.chain
      (project (tailWordWiring n B)).outputs).2 (c.outputs i)).val=_
  rw [GateChain.splice_spliceWireIndex]
  simp only [project,GateChain.gateCount,Nat.add_zero,spliceWireIndex_primary]

theorem sumTail_gateCount {n B : ℕ} (c : BooleanCircuit (n*B) B) :
    (sumTail c).chain.gateCount=c.gateCount := by
  change (sumTail c).gateCount=c.gateCount
  rw [sumTail,compose_gateCount,project_gateCount,zero_add]

theorem sumStepWiring_index {n B : ℕ} (c : BooleanCircuit (n*B) B)
    (N : ℕ) (wiring : Fin ((n+1)*B) → ℕ) :
    (fun j => spliceWireIndex ((n+1)*B) N wiring (sumStepWiring c j).val)=
      Fin.addCases (fun j => wiring (wordWire 0 j))
        (fun j => spliceWireIndex (n*B) N (fun k => wiring (tailWordWiring n B k)) (c.outputs j).val) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [sumStepWiring,Fin.addCases_left,GateChain.inputWire_val,spliceWireIndex_primary]
  · simpa only [sumStepWiring,Fin.addCases_right] using sumTail_output_index c N wiring i

/-- Execute the actual tail circuit, then one actual false carry and its low-first ripple chain. -/
theorem sumStep_spliceRecords {n B : ℕ} (c : BooleanCircuit (n*B) B)
    (N : ℕ) (wiring : Fin ((n+1)*B) → ℕ) :
    (sumStep c).chain.spliceRecords N wiring=
      c.chain.spliceRecords N (fun i => wiring (tailWordWiring n B i)) ++
      ([⟨0,0,0⟩] ++ rippleRecordList B (N+c.gateCount+1)
        (fun i => wiring (wordWire 0 i))
        (fun i => spliceWireIndex (n*B) N (fun j => wiring (tailWordWiring n B j)) (c.outputs i).val)
        (N+c.gateCount)) := by
  change ((sumTail c).chain.splice (addWords B).chain (sumStepWiring c)).1.spliceRecords N wiring=_
  rw [GateChain.splice_spliceRecords,sumTail_spliceRecords,sumTail_gateCount,
    sumStepWiring_index,addWords_spliceRecords]
  simp only [Fin.addCases_left,Fin.addCases_right,Nat.add_assoc]

theorem sumStep_output_index {n B : ℕ} (c : BooleanCircuit (n*B) B)
    (N : ℕ) (wiring : Fin ((n+1)*B) → ℕ) (i : Fin B) :
    spliceWireIndex ((n+1)*B) N wiring ((sumStep c).outputs i).val=
      N+c.gateCount+1+16*(B-1-i.val)+13 := by
  change spliceWireIndex ((n+1)*B) N wiring
    (((sumTail c).chain.splice (addWords B).chain (sumStepWiring c)).2 ((addWords B).outputs i)).val=_
  rw [GateChain.splice_spliceWireIndex,addWords_output_index,sumTail_gateCount]

/-- Width zero is literally a projection, including for a nonempty family. -/
theorem sumWords_zero_width_spliceRecords (n N : ℕ) (wiring : Fin (n*0) → ℕ) :
    (sumWords n 0).chain.spliceRecords N wiring=[] := rfl

/-- A positive-width empty sum emits its one shared false wire. -/
theorem sumWords_nil_spliceRecords (B N : ℕ) (wiring : Fin (0*(B+1)) → ℕ) :
    (sumWords 0 (B+1)).chain.spliceRecords N wiring=[⟨0,0,0⟩] := rfl

theorem sumWords_nil_output_index (B N : ℕ) (wiring : Fin (0*(B+1)) → ℕ) (i : Fin (B+1)) :
    spliceWireIndex (0*(B+1)) N wiring ((sumWords 0 (B+1)).outputs i).val=N := by
  simp [sumWords,sumWordsPositive,spliceWireIndex]

/-- Recursion runs the highest indexed words first; the final appended adder consumes word zero. -/
theorem sumWords_cons_spliceRecords (n B N : ℕ) (wiring : Fin ((n+1)*(B+1)) → ℕ) :
    (sumWords (n+1) (B+1)).chain.spliceRecords N wiring=
      (sumWords n (B+1)).chain.spliceRecords N (fun i => wiring (tailWordWiring n (B+1) i)) ++
      ([⟨0,0,0⟩] ++ rippleRecordList (B+1) (N+(sumWords n (B+1)).gateCount+1)
        (fun i => wiring (wordWire 0 i))
        (fun i => spliceWireIndex (n*(B+1)) N
          (fun j => wiring (tailWordWiring n (B+1) j)) ((sumWords n (B+1)).outputs i).val)
        (N+(sumWords n (B+1)).gateCount)) :=
  sumStep_spliceRecords (sumWords n (B+1)) N wiring

theorem sumWords_cons_output_index (n B N : ℕ) (wiring : Fin ((n+1)*(B+1)) → ℕ)
    (i : Fin (B+1)) :
    spliceWireIndex ((n+1)*(B+1)) N wiring ((sumWords (n+1) (B+1)).outputs i).val=
      N+(sumWords n (B+1)).gateCount+1+16*(B+1-1-i.val)+13 := by
  simpa only [sumWords,sumWordsPositive] using
    (sumStep_output_index (sumWords n (B+1)) N wiring i)

end BooleanCircuit
namespace GateChain

theorem splice_sumStep_records {m N n B : ℕ} (base : GateChain m N)
    (c : BooleanCircuit (n*B) B) (wiring : Fin ((n+1)*B) → Fin N) :
    (base.splice (BooleanCircuit.sumStep c).chain wiring).1.records=
      (base.splice c.chain (fun j => wiring (BooleanCircuit.tailWordWiring n B j))).1.records ++
      ([⟨0,0,0⟩] ++ rippleRecordList B (N+c.gateCount+1)
        (fun i => (wiring (BooleanCircuit.wordWire 0 i)).val)
        (fun i => ((base.splice c.chain (fun j => wiring (BooleanCircuit.tailWordWiring n B j))).2
          (c.outputs i)).val) (N+c.gateCount)) := by
  simp_rw [splice_records,BooleanCircuit.sumStep_spliceRecords,splice_wire_val]
  exact (List.append_assoc _ _ _).symm

theorem splice_sumStep_ramWords {m N n B : ℕ} (base : GateChain m N)
    (c : BooleanCircuit (n*B) B) (wiring : Fin ((n+1)*B) → Fin N) :
    (base.splice (BooleanCircuit.sumStep c).chain wiring).1.ramWords=
      (base.splice c.chain (fun j => wiring (BooleanCircuit.tailWordWiring n B j))).1.ramWords ++
      ([0,0,0] ++ (rippleRecordList B (N+c.gateCount+1)
        (fun i => (wiring (BooleanCircuit.wordWire 0 i)).val)
        (fun i => ((base.splice c.chain (fun j => wiring (BooleanCircuit.tailWordWiring n B j))).2
          (c.outputs i)).val) (N+c.gateCount)).flatMap GateRecord.words) := by
  unfold ramWords
  rw [splice_sumStep_records,List.flatMap_append,List.flatMap_append]
  rfl

theorem splice_sumStep_output {m N n B : ℕ} (base : GateChain m N)
    (c : BooleanCircuit (n*B) B) (wiring : Fin ((n+1)*B) → Fin N) (i : Fin B) :
    ((base.splice (BooleanCircuit.sumStep c).chain wiring).2
      ((BooleanCircuit.sumStep c).outputs i)).val=N+c.gateCount+1+16*(B-1-i.val)+13 := by
  rw [splice_wire_val,BooleanCircuit.sumStep_output_index]

theorem splice_sumWords_zero_width_ramWords {m N : ℕ} (base : GateChain m N)
    (n : ℕ) (wiring : Fin (n*0) → Fin N) :
    (base.splice (BooleanCircuit.sumWords n 0).chain wiring).1.ramWords=base.ramWords := by
  unfold ramWords
  rw [splice_records,BooleanCircuit.sumWords_zero_width_spliceRecords,List.append_nil]

theorem splice_sumWords_nil_ramWords {m N : ℕ} (base : GateChain m N)
    (B : ℕ) (wiring : Fin (0*(B+1)) → Fin N) :
    (base.splice (BooleanCircuit.sumWords 0 (B+1)).chain wiring).1.ramWords=
      base.ramWords++[0,0,0] := by
  unfold ramWords
  rw [splice_records,BooleanCircuit.sumWords_nil_spliceRecords,List.flatMap_append]
  rfl

theorem splice_sumWords_nil_output {m N : ℕ} (base : GateChain m N)
    (B : ℕ) (wiring : Fin (0*(B+1)) → Fin N) (i : Fin (B+1)) :
    ((base.splice (BooleanCircuit.sumWords 0 (B+1)).chain wiring).2
      ((BooleanCircuit.sumWords 0 (B+1)).outputs i)).val=N := by
  rw [splice_wire_val,BooleanCircuit.sumWords_nil_output_index]

theorem splice_sumWords_cons_ramWords {m N : ℕ} (base : GateChain m N)
    (n B : ℕ) (wiring : Fin ((n+1)*(B+1)) → Fin N) :
    (base.splice (BooleanCircuit.sumWords (n+1) (B+1)).chain wiring).1.ramWords=
      (base.splice (BooleanCircuit.sumWords n (B+1)).chain
        (fun j => wiring (BooleanCircuit.tailWordWiring n (B+1) j))).1.ramWords ++
      ([0,0,0] ++ (rippleRecordList (B+1) (N+(BooleanCircuit.sumWords n (B+1)).gateCount+1)
        (fun i => (wiring (BooleanCircuit.wordWire 0 i)).val)
        (fun i => ((base.splice (BooleanCircuit.sumWords n (B+1)).chain
          (fun j => wiring (BooleanCircuit.tailWordWiring n (B+1) j))).2
          ((BooleanCircuit.sumWords n (B+1)).outputs i)).val)
        (N+(BooleanCircuit.sumWords n (B+1)).gateCount)).flatMap GateRecord.words) :=
  splice_sumStep_ramWords base (BooleanCircuit.sumWords n (B+1)) wiring

theorem splice_sumWords_cons_output {m N : ℕ} (base : GateChain m N)
    (n B : ℕ) (wiring : Fin ((n+1)*(B+1)) → Fin N) (i : Fin (B+1)) :
    ((base.splice (BooleanCircuit.sumWords (n+1) (B+1)).chain wiring).2
      ((BooleanCircuit.sumWords (n+1) (B+1)).outputs i)).val=
      N+(BooleanCircuit.sumWords n (B+1)).gateCount+1+16*(B+1-1-i.val)+13 := by
  rw [splice_wire_val,BooleanCircuit.sumWords_cons_output_index]

end GateChain
end Autoformalization.ReLUQuadrature
