module

public import Autoformalization.ReLUQuadrature.WordNegation
public import Autoformalization.ReLUQuadrature.WordGateRecords
public import Autoformalization.ReLUQuadrature.ConstantGateRecords

/-! Exact physical records and output references of the existing source word-negation circuit. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Source chronology: NOTs, shared false/true, false carry, and the original low-first ripple. -/
def negateRecordList (B n : ℕ) (inputs : Fin B → ℕ) : List GateRecord :=
  List.ofFn (fun i => ⟨1,inputs i,0⟩) ++ [⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,0⟩] ++
    rippleRecordList B (n+B+3) (fun i => n+i.val)
      (fun i => n+B+(signedBits B 1 i).toNat) (n+B+2)

namespace BooleanCircuit

theorem negatePreparation_spliceRecords (B n : ℕ) (wiring : Fin B → ℕ) :
    ((bitwiseNot B).parallel (constBits B B (signedBits B 1))).chain.spliceRecords n wiring=
      List.ofFn (fun i => (⟨1,wiring i,0⟩ : GateRecord))++[⟨0,0,0⟩,⟨0,1,0⟩] := by
  change (((bitwiseNot B).chain.splice (constBits B B (signedBits B 1)).chain
    (bitwiseNot B).chain.inputWire).1).spliceRecords n wiring=_
  rw [GateChain.splice_spliceRecords,bitwiseNot_spliceRecords,constBits_spliceRecords]

theorem negatePreparation_output_index (B n : ℕ) (wiring : Fin B → ℕ) (i : Fin (B+B)) :
    spliceWireIndex B n wiring
      (((bitwiseNot B).parallel (constBits B B (signedBits B 1))).outputs i).val=
      Fin.append (fun j => n+j.val) (fun j => n+B+(signedBits B 1 j).toNat) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [parallel,Fin.addCases_left,Fin.val_castAdd,Fin.append_left]
    exact bitwiseNot_output_index B n wiring j
  · simp only [parallel,Fin.addCases_right,Fin.append_right]
    rw [GateChain.splice_spliceWireIndex,constBits_output_index]
    have hg : (bitwiseNot B).chain.gateCount=B := bitwiseNot_gateCount B
    rw [hg]

theorem negateWord_spliceRecords (B n : ℕ) (wiring : Fin B → ℕ) :
    (negateWord B).chain.spliceRecords n wiring=negateRecordList B n wiring := by
  change ((((bitwiseNot B).parallel (constBits B B (signedBits B 1))).chain.splice
    (addWords B).chain ((bitwiseNot B).parallel (constBits B B (signedBits B 1))).outputs).1).spliceRecords n wiring=_
  rw [GateChain.splice_spliceRecords,negatePreparation_spliceRecords,addWords_spliceRecords]
  have hg : ((bitwiseNot B).parallel (constBits B B (signedBits B 1))).chain.gateCount=B+2 := by
    change ((bitwiseNot B).parallel (constBits B B (signedBits B 1))).gateCount=_
    rw [parallel_gateCount,bitwiseNot_gateCount,constBits_gateCount]
  rw [hg]
  simp only [negatePreparation_output_index,Fin.append_left,Fin.append_right]
  simp only [negateRecordList,List.append_assoc,List.cons_append,List.nil_append,Nat.add_assoc]

theorem negateWord_output_index (B n : ℕ) (wiring : Fin B → ℕ) (i : Fin B) :
    spliceWireIndex B n wiring ((negateWord B).outputs i).val=n+B+3+16*(B-1-i.val)+13 := by
  change spliceWireIndex B n wiring
    ((((bitwiseNot B).parallel (constBits B B (signedBits B 1))).chain.splice
      (addWords B).chain ((bitwiseNot B).parallel (constBits B B (signedBits B 1))).outputs).2
        ((addWords B).outputs i)).val=_
  rw [GateChain.splice_spliceWireIndex,addWords_output_index]
  have hg : ((bitwiseNot B).parallel (constBits B B (signedBits B 1))).chain.gateCount=B+2 := by
    change ((bitwiseNot B).parallel (constBits B B (signedBits B 1))).gateCount=_
    rw [parallel_gateCount,bitwiseNot_gateCount,constBits_gateCount]
  rw [hg]
  omega

end BooleanCircuit

theorem negateRecordList_length (B n : ℕ) (inputs : Fin B → ℕ) :
    (negateRecordList B n inputs).length=17*B+3 := by
  rw [← BooleanCircuit.negateWord_spliceRecords,GateChain.spliceRecords_length]
  exact BooleanCircuit.negateWord_gateCount B

def negateWordRecords (B n : ℕ) (inputs : Fin B → ℕ) : List ℕ :=
  (negateRecordList B n inputs).flatMap GateRecord.words

theorem negateWordRecords_length (B n : ℕ) (inputs : Fin B → ℕ) :
    (negateWordRecords B n inputs).length=51*B+9 := by
  unfold negateWordRecords
  simp only [List.length_flatMap,GateRecord.words_length,List.map_const',List.sum_replicate,negateRecordList_length,smul_eq_mul]
  omega

theorem negateWordRecords_zero (n : ℕ) (inputs : Fin 0 → ℕ) :
    negateWordRecords 0 n inputs=[0,0,0,0,1,0,0,0,0] := by
  simp [negateWordRecords,negateRecordList,rippleRecordList,GateRecord.words]

namespace GateChain

theorem splice_negateWord_records {m n : ℕ} (base : GateChain m n) (B : ℕ) (wiring : Fin B → Fin n) :
    (base.splice (BooleanCircuit.negateWord B).chain wiring).1.records=
      base.records++negateRecordList B n (fun i => (wiring i).val) := by
  rw [splice_records,BooleanCircuit.negateWord_spliceRecords]

theorem splice_negateWord_ramWords {m n : ℕ} (base : GateChain m n) (B : ℕ) (wiring : Fin B → Fin n) :
    (base.splice (BooleanCircuit.negateWord B).chain wiring).1.ramWords=
      base.ramWords++negateWordRecords B n (fun i => (wiring i).val) := by
  unfold ramWords
  rw [splice_negateWord_records,List.flatMap_append]
  rfl

theorem splice_negateWord_output {m n : ℕ} (base : GateChain m n) (B : ℕ)
    (wiring : Fin B → Fin n) (i : Fin B) :
    ((base.splice (BooleanCircuit.negateWord B).chain wiring).2 ((BooleanCircuit.negateWord B).outputs i)).val=
      n+B+3+16*(B-1-i.val)+13 := by
  rw [splice_wire_val,BooleanCircuit.negateWord_output_index]

end GateChain
end Autoformalization.ReLUQuadrature
