module

public import Autoformalization.ReLUQuadrature.GridInputCircuit
public import Autoformalization.ReLUQuadrature.GateRecords

/-! Exact physical records and output indices of the source grid-input circuit. -/

public section
namespace Autoformalization.ReLUQuadrature
namespace BooleanCircuit

theorem zeroPad_ramWords (m B : ℕ) (h : m≤B) : (zeroPad m B h).chain.ramWords=[0,0,0] := rfl

theorem zeroPad_output_index (m B : ℕ) (h : m≤B) (i : Fin B) :
    ((zeroPad m B h).outputs i).val=if i.val<B-m then m else i.val-(B-m) := by
  simp only [zeroPad,padZeros,Fin.addCases,Fin.val_cast]
  split_ifs <;> simp

end BooleanCircuit
namespace Network

theorem gridInputCircuit_ramWords (Φ : Network) (m : ℕ) : (Φ.gridInputCircuit m).chain.ramWords=[0,0,0] := rfl

theorem gridInputCircuit_output_index (Φ : Network) (m : ℕ) (i : Fin (Φ.B m)) :
    ((Φ.gridInputCircuit m).outputs i).val=if i.val<Φ.B m-m then m else i.val-(Φ.B m-m) :=
  BooleanCircuit.zeroPad_output_index m (Φ.B m) _ i

end Network
end Autoformalization.ReLUQuadrature
