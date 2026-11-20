module

public import Autoformalization.ReLUQuadrature.MachineComparator
public import Autoformalization.ReLUQuadrature.CountingReduction

/-! Exact source records and ports for the final threshold-circuit extension. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature.BooleanCircuit

/-- The literal initial circuit in `thresholdCircuit`, with the additional free inputs. -/
def thresholdLifted {m k : ℕ} (c : BooleanCircuit m k) : BooleanCircuit (m+k) k :=
  c.compose (project (fun i : Fin m => i.castAdd k))

/-- The literal comparator wiring of the existing threshold circuit. -/
def thresholdPorts {m k : ℕ} (c : BooleanCircuit m k) : Fin (k+k) → Fin c.thresholdLifted.wires :=
  Fin.addCases (fun i : Fin k => c.thresholdLifted.chain.inputWire (i.natAdd m)) c.thresholdLifted.outputs

theorem thresholdLifted_gateCount {m k : ℕ} (c : BooleanCircuit m k) :
    c.thresholdLifted.gateCount=c.gateCount := by
  simp [thresholdLifted,compose_gateCount,project_gateCount]

theorem thresholdLifted_wires {m k : ℕ} (c : BooleanCircuit m k) :
    c.thresholdLifted.wires=m+k+c.gateCount := by
  have h : c.thresholdLifted.wires=(m+k)+c.thresholdLifted.gateCount :=
    c.thresholdLifted.chain.wireCount_eq
  simpa only [thresholdLifted_gateCount] using h

theorem thresholdPorts_left {m k : ℕ} (c : BooleanCircuit m k) (i : Fin k) :
    (c.thresholdPorts (i.castAdd k)).val=m+i.val := by
  simp [thresholdPorts,GateChain.inputWire_val]

theorem thresholdPorts_right {m k : ℕ} (c : BooleanCircuit m k) (i : Fin k) :
    (c.thresholdPorts (i.natAdd k)).val=(c.thresholdLifted.outputs i).val := by
  simp only [thresholdPorts,Fin.addCases_right]

theorem thresholdCircuit_ramWords {m k : ℕ} (c : BooleanCircuit m k) :
    c.thresholdCircuit.chain.ramWords=c.thresholdLifted.chain.ramWords++
      comparatorWords k c.thresholdLifted.wires (fun i => m+i.val)
        (fun i => (c.thresholdLifted.outputs i).val) := by
  change (c.thresholdLifted.chain.splice (lessThanCircuit k).chain c.thresholdPorts).1.ramWords=_
  rw [GateChain.splice_lessThanCircuit_ramWords]
  simp only [thresholdPorts_left,thresholdPorts_right,comparatorWords,compareWordRecords]

theorem thresholdCircuit_output_val {m k : ℕ} (c : BooleanCircuit m k) :
    (c.thresholdCircuit.outputs 0).val=c.thresholdLifted.wires+17*k := by
  change ((c.thresholdLifted.chain.splice (lessThanCircuit k).chain c.thresholdPorts).2
    ((lessThanCircuit k).outputs 0)).val=_
  exact GateChain.splice_lessThanCircuit_output c.thresholdLifted.chain k c.thresholdPorts

theorem thresholdCircuit_wires {m k : ℕ} (c : BooleanCircuit m k) :
    c.thresholdCircuit.wires=c.thresholdLifted.wires+1+17*k := by
  change c.thresholdLifted.wires+(lessThanCircuit k).gateCount=_
  rw [lessThanCircuit_gateCount]
  omega

end Autoformalization.ReLUQuadrature.BooleanCircuit
