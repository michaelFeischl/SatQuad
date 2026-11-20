module

public import Autoformalization.ReLUQuadrature.MachineGridLaunch
public import Autoformalization.ReLUQuadrature.NetworkCircuit

/-! Literal source grid packing characterized by the actual generated records and ports. -/

public section
namespace Autoformalization.ReLUQuadrature

/-- Packing the single grid word changes only its dependent index type. -/
theorem Network.gridInputPackedCircuit_splice_ramWords (Φ : Network) (m : ℕ)
    {P N : ℕ} (base : GateChain P N) (wiring : Fin m → Fin N) :
    (base.splice (Φ.gridInputPackedCircuit m).chain wiring).1.ramWords=base.ramWords++[0,0,0] :=
  GateChain.splice_zeroPad_ramWords base m (Φ.B m) (by have := Φ.input_width_le_B m; omega) wiring

theorem Network.gridInputPackedCircuit_splice_output (Φ : Network) (m : ℕ)
    {P N : ℕ} (base : GateChain P N) (hmN : m ≤ N)
    (i : Fin (((1 : ℕ+) : ℕ)*Φ.B m)) :
    ((base.splice (Φ.gridInputPackedCircuit m).chain (gridInputWiring m N hmN)).2
      ((Φ.gridInputPackedCircuit m).outputs i)).val=
        if i.val<Φ.B m-m then N else i.val-(Φ.B m-m) := by
  exact GateChain.splice_zeroPad_initial_output base m (Φ.B m) (by have := Φ.input_width_le_B m; omega) hmN
    ⟨i.val,by simpa using i.isLt⟩

/-- Source ports are the actual RAM values already emitted by the fixed launch program. -/
theorem GridLaunchPost.source_ports {Φ : Network} {pc m N O G E : ℕ} {before after : MachineState}
    (post : GridLaunchPost before after pc m (Φ.B m) N O G E)
    {P : ℕ} (base : GateChain P N) (hmN : m ≤ N)
    (i : Fin (((1 : ℕ+) : ℕ)*Φ.B m)) :
    after.memory (O+i.val)=
      ((base.splice (Φ.gridInputPackedCircuit m).chain (gridInputWiring m N hmN)).2
        ((Φ.gridInputPackedCircuit m).outputs i)).val := by
  rw [Φ.gridInputPackedCircuit_splice_output m base hmN i]
  exact post.outputs_eq ⟨i.val,by simpa using i.isLt⟩

/-- The launch's actual three emitted words are precisely the source grid gate's suffix. -/
theorem GridLaunchPost.source_records {Φ : Network} {pc m N O G E : ℕ} {before after : MachineState}
    (post : GridLaunchPost before after pc m (Φ.B m) N O G E)
    {P : ℕ} (base : GateChain P N) (hmN : m ≤ N) :
    (base.splice (Φ.gridInputPackedCircuit m).chain (gridInputWiring m N hmN)).1.ramWords=
      base.ramWords++List.ofFn (fun i : Fin 3 => after.memory (G+i.val)) := by
  rw [Φ.gridInputPackedCircuit_splice_ramWords m base]
  congr 1
  have he : (fun i : Fin 3 => after.memory (G+i.val))=(fun _ : Fin 3 => 0) := funext post.records_eq
  rw [he]
  rfl

end Autoformalization.ReLUQuadrature
