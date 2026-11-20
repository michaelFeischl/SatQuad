module

public import Autoformalization.ReLUQuadrature.MachineSourceCompilerPost
public import Autoformalization.ReLUQuadrature.CompilerWorkspaceLayout

/-! Source-derived capacities, actual metadata projections and exact initial grid references. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- The thirteen real address cells are projected from the actual produced metadata, not supplied anew. -/
theorem CompilerGridPost.addresses_eq {Φ : Network} {m k N pc : ℕ} {s : MachineState}
    (post : CompilerGridPost Φ m k N pc s) (i : Fin 13) :
    s.memory ((Φ.compilerWorkspace m).metadata+8+i.val)=
      (compilerAddressWords (Φ.compilerWorkspace m))[i.val]'i.isLt := by
  have h:=post.metadata_eq ⟨8+i.val,by have := i.isLt; omega⟩
  fin_cases i <;> exact h

/-- The traversal reads the actual fixed-point exponent at metadata offset3. -/
theorem CompilerGridPost.exponent_eq {Φ : Network} {m k N pc : ℕ} {s : MachineState}
    (post : CompilerGridPost Φ m k N pc s) :
    s.memory ((Φ.compilerWorkspace m).metadata+3)=Φ.f.val := post.metadata_eq 3

namespace Network

/-- Source resource scale in the order used by the complete traversal's actual step bound. -/
theorem sourceTraversal_scale (Φ : Network) (m : ℕ) :
    Φ.layers.depth*(Φ.maxWidth^2*(Φ.B m*Φ.p.val))=Φ.S m := by
  change Φ.depth*(Φ.maxWidth^2*(Φ.B m*Φ.p.val))=Φ.S m
  rw [Network.S]
  ring

/-- The source uniform gate bound also applies before the grid false gate and final slice. -/
theorem sourceTraversal_gates_le (Φ : Network) (m : ℕ) :
    (Φ.layers.circuit Φ.f.val m (Φ.B m)).gateCount ≤ 256*Φ.S m := by
  have hB : 0<Φ.B m := by have := Φ.input_width_le_B m; omega
  have h:=Φ.layers.circuit_gateCount_le Φ.f.val m (Φ.B m) Φ.maxWidth hB le_rfl
  simpa only [Network.S,Network.depth,Nat.mul_assoc] using h

/-- Every traversal capacity is discharged from source parameters and the actual primary-wire reservation. -/
theorem sourceTraversal_caps (Φ : Network) (m k N : ℕ) (hk : k ≤ m) (hN : N ≤ m+k) :
    (Φ.p : ℕ) ≤ Φ.B m ∧ m+Φ.layers.depth*Φ.f.val ≤ Φ.B m ∧
    (Φ.compilerWorkspace m).gates+3+3*(Φ.layers.circuit Φ.f.val m (Φ.B m)).gateCount ≤ 1024*Φ.S m ∧
    N+1+(Φ.layers.circuit Φ.f.val m (Φ.B m)).gateCount ≤ 1024*Φ.S m := by
  have hp:=Φ.p_add_wordLength_maxWidth_le_B m
  have hq:=Φ.output_exponent_le_B m
  have hc:=Φ.sourceTraversal_gates_le m
  have hg:=Φ.compilerWorkspace_gates_le m
  have hs:=Φ.S_pos m
  have hm:=Φ.m_le_S m
  change m+Φ.layers.depth*Φ.f.val ≤ Φ.B m at hq
  exact ⟨by omega,hq,by omega,by omega⟩

/-- Every physically stored padding/input reference is a valid input to the following network circuit. -/
theorem sourceGrid_reference_lt (Φ : Network) (m N : ℕ) (hmN : m ≤ N)
    (i : Fin (((1 : ℕ+) : ℕ)*Φ.B m)) :
    (if i.val<Φ.B m-m then N else i.val-(Φ.B m-m))<N+1 := by
  have hB : m ≤ Φ.B m := by have := Φ.input_width_le_B m; omega
  have hi : i.val<Φ.B m := by simpa only [PNat.val_ofNat,Nat.one_mul] using i.isLt
  split_ifs <;> omega

/-- Literal numerator gate order at the real global append offset, including the first false gate. -/
theorem numeratorCircuit_spliceWords (Φ : Network) (m N : ℕ) (hmN : m ≤ N) :
    (Φ.numeratorCircuit m).chain.spliceWords N (fun i => i.val)=
      [0,0,0]++(Φ.layers.circuit Φ.f.val m (Φ.B m)).chain.spliceWords (N+1)
        (fun i => if i.val<Φ.B m-m then N else i.val-(Φ.B m-m)) := by
  have h:=Φ.evaluationCircuit_spliceRecords m 0 N (Nat.zero_le _) hmN
  change (Φ.numeratorCircuit m).chain.spliceRecords N (fun i => i.val)=_ at h
  simp only [GateChain.spliceWords,h,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,GateRecord.words]

/-- The full numerator word uses the exact existing grid map and subsequent network output ports. -/
theorem numeratorCircuit_output_index (Φ : Network) (m N : ℕ) (hmN : m ≤ N)
    (i : Fin (Φ.B m)) :
    spliceWireIndex m N (fun j => j.val) ((Φ.numeratorCircuit m).outputs i).val=
      spliceWireIndex (((1 : ℕ+) : ℕ)*Φ.B m) (N+1)
        (fun j => if j.val<Φ.B m-m then N else j.val-(Φ.B m-m))
        ((Φ.layers.circuit Φ.f.val m (Φ.B m)).outputs i).val := by
  rw [numeratorCircuit,BooleanCircuit.compose_output_index,gridInputPackedCircuit_gateCount]
  simp only [gridInputPackedCircuit_output_index Φ m N hmN]

end Network
end Autoformalization.ReLUQuadrature
