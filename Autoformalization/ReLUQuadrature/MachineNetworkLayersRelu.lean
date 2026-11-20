module

public import Autoformalization.ReLUQuadrature.MachineNetworkLayersMemory
public import Autoformalization.ReLUQuadrature.MachineReluBatch

/-! Actual hidden-stage preparation, whole ReLU batch, saved-control restoration and loop return. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem networkLayers_reluFuel_le (n B : ℕ) :
    reluBatchFuel n B ≤ 64*(n+1)*(B+1) := by
  unfold reluBatchFuel
  split_ifs <;> nlinarith only [Nat.zero_le n, Nat.zero_le B, Nat.zero_le (n*B)]

structure NetworkLayersReluPost (before after : MachineState) (E P q f n B N L O M G : ℕ) : Prop where
  pc_eq : after.pc=0
  halted_eq : after.halted=false
  metadata_eq : after.memory 0=E
  next_eq : after.memory 15=P
  scale_eq : after.memory 17=q+f
  width_eq : after.memory 20=B
  wire_eq : after.memory 8=N+n*(if B=0 then 0 else B+1)
  gate_pointer_eq : after.memory 12=G+3*n*(if B=0 then 0 else B+1)
  headers_eq : ∀ a, a∈[1,2,3] → after.memory a=before.memory a
  input_table_eq : ∀ i : Fin (n*B), after.memory (O+i.val)=before.memory (O+i.val)
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ a, 32≤a → (a<E+52 ∨ E+54≤a) →
    (a<L ∨ L+n*B≤a) → (a<M ∨ M+B≤a) →
    (a<G ∨ G+3*n*(if B=0 then 0 else B+1)≤a) → after.memory a=before.memory a

/-- The actual hidden-stage body consumes the completed affine ports and returns to PC0. -/
theorem machineSteps_networkLayers_relu (tail : Program) (o : Oracle)
    {I N : ℕ} (base : GateChain I N) (n B : ℕ) (wiring : Fin (n*B) → Fin N)
    (s : MachineState) (E P q f L O M G cap : ℕ)
    (hp : s.pc=1146) (hh : s.halted=false)
    (h0 : s.memory 0=E) (h15 : s.memory 15=P) (h17 : s.memory 17=q)
    (h11 : s.memory 11=n) (h20 : s.memory 20=B) (h8 : s.memory 8=N) (h12 : s.memory 12=G)
    (hf : s.memory (E+3)=f) (hL : s.memory (E+8)=L)
    (hO : s.memory (E+9)=O) (hM : s.memory (E+16)=M)
    (hE : 32≤E) (hEL : E+64≤L) (hLO : L+n*B≤O) (hOM : O+n*B≤M) (hMG : M+B≤G)
    (hPC : P≤cap) (hqC : q+f≤cap) (hnC : n≤cap)
    (hGC : G+3*n*(if B=0 then 0 else B+1)≤cap)
    (hNC : N+n*(if B=0 then 0 else B+1)≤cap)
    (hinputs : ∀ i : Fin (n*B), s.memory (O+i.val)=(wiring i).val) :
    ∃ result, machineSteps (networkLayersPrefix++tail) o (20+reluBatchFuel n B+7) s=some result ∧
      NetworkLayersReluPost s result E P q f n B N L O M G ∧
      (base.splice (BooleanCircuit.reluBatch n B).chain wiring).1.ramWords=
        base.ramWords++List.ofFn (fun i : Fin (reluBatchWordRecords n B N (fun j => (wiring j).val)).length =>
          result.memory (G+i.val)) ∧
      (∀ i : Fin n, ∀ j : Fin B, result.memory (L+B*i.val+j.val)=
        ((base.splice (BooleanCircuit.reluBatch n B).chain wiring).2
          ((BooleanCircuit.reluBatch n B).outputs (BooleanCircuit.wordWire i j))).val) ∧
      result.elapsed≤s.elapsed+20000*(n+1)*(B+1)*wordLength cap := by
  obtain ⟨p,hrp,pp,cp⟩ := machineSteps_networkLayers_prepare networkLayersBeforePrepare
    (relocateProgram 1166 reluBatchPrefix++networkLayersRestore++tail) o s E P q f n L O M cap
    networkLayersBeforePrepare_length hp hh h0 h15 h17 h11 hf hL hO hM hE
    (by omega) hPC hqC hnC (by omega) (by omega) (by omega)
  have pm (a : ℕ) (h13 : a≠13) (h15 : a≠15) (h16 : a≠16) (h17 : a≠17)
      (h22 : a≠22) (h23 : a≠23) (h30 : a≠30) (h52 : a≠E+52) (h53 : a≠E+53) :
      p.memory a=s.memory a := pp.memory_eq a h13 h15 h16 h17 h22 h23 h30 h52 h53
  have pheap (a : ℕ) (ha : L≤a) : p.memory a=s.memory a :=
    pm a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let frame := {p with pc:=0,elapsed:=0}
  obtain ⟨r,hrr,rp,cr,records,outputs⟩ := machineSteps_reluBatch_splice [] o base n B wiring frame
    O L M G cap rfl pp.halted_eq pp.width_eq pp.input_eq pp.output_eq
    ((pm 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)).trans h20)
    pp.mask_eq
    ((pm 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)).trans h8)
    ((pm 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)).trans h12)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hMG
    (Or.inl hLO) (Or.inl (by omega)) (Or.inr hOM) hGC hNC
    (fun i => (pheap _ (by omega)).trans (hinputs i))
  simp only [List.append_nil] at hrr
  obtain ⟨elapsed,hrel,crel⟩ := machineSteps_relocate networkLayersBeforeRelu reluBatchPrefix
    (networkLayersRestore++tail) 1166 networkLayersBeforeRelu_length o (reluBatchFuel n B) frame r hrr p.elapsed
  have hentry : frame.relocate 1166 p.elapsed=p := by
    change {p with pc:=1166}=p
    rw [←pp.pc_eq]
  rw [hentry] at hrel
  let t := r.relocate 1166 elapsed
  have tpc : t.pc=1227 := by change 1166+r.pc=1227; rw [rp.pc_eq]
  have tmeta (a : ℕ) (ha : 32≤a) (hsmall : a<E+64) : t.memory a=p.memory a :=
    rp.memory_eq a (by simp only [reluBatchScratch,reluMaskScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]; omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have t0 : t.memory 0=E := by
    change r.memory 0=E
    rw [rp.memory_eq 0 (by decide) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
    exact (pm 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)).trans h0
  obtain ⟨u,hru,up,cu⟩ := machineSteps_networkLayers_restore networkLayersBeforeRestore tail o t E P (q+f) cap
    networkLayersBeforeRestore_length tpc rp.halted_eq t0
    ((tmeta _ (by omega) (by omega)).trans pp.next_eq)
    ((tmeta _ (by omega) (by omega)).trans pp.saved_scale_eq) hE (by omega) hPC hqC
  have um (a : ℕ) (ha : 32≤a) : u.memory a=r.memory a :=
    up.memory_eq a (by omega) (by omega) (by omega)
  refine ⟨u,?_,?_,?_,?_,?_⟩
  · have hpRun : machineSteps (networkLayersPrefix++tail) o 20 s=some p := by
      simpa only [networkLayersPrefix,networkLayersBeforeRestore,networkLayersBeforeRelu,List.append_assoc] using hrp
    have hrRun : machineSteps (networkLayersPrefix++tail) o (reluBatchFuel n B) p=some t := by
      simpa only [networkLayersPrefix,networkLayersBeforeRestore,List.append_assoc] using hrel
    rw [machineSteps_add,machineSteps_add,hpRun,Option.bind_some,hrRun,Option.bind_some]
    exact hru
  · refine ⟨up.pc_eq,up.halted_eq,?_,up.next_eq,up.scale_eq,?_,?_,?_,?_,?_,
      up.input_eq.trans (rp.input_eq.trans pp.input_stream_eq),
      up.answer_eq.trans (rp.answer_eq.trans pp.answer_eq),
      up.output_eq.trans (rp.output_eq.trans pp.output_stream_eq),
      up.query_eq.trans (rp.query_eq.trans pp.query_eq),
      up.history_eq.trans (rp.history_eq.trans pp.history_eq),?_⟩
    · exact (up.memory_eq 0 (by decide) (by decide) (by decide)).trans t0
    · exact (up.memory_eq 20 (by decide) (by decide) (by decide)).trans rp.width_eq
    · exact (up.memory_eq 8 (by decide) (by decide) (by decide)).trans rp.wire_eq
    · exact (up.memory_eq 12 (by decide) (by decide) (by decide)).trans rp.gate_pointer_eq
    · intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl
      all_goals rw [up.memory_eq _ (by decide) (by decide) (by decide)]
      all_goals dsimp only [t,MachineState.relocate]
      all_goals rw [rp.memory_eq _ (by decide) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      all_goals exact pm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    · intro i
      rw [um _ (by omega),rp.input_table_eq]
      exact (hinputs i).symm
    · intro a ha he hl hm hg
      rw [um a ha,rp.memory_eq a (by simp only [reluBatchScratch,reluMaskScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]; omega) hg hl hm]
      exact pm a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [records]
    congr 1
    apply congrArg List.ofFn
    funext i
    exact (um _ (by omega)).symm
  · intro i j
    rw [um _ (by omega)]
    exact outputs i j
  · have W := wordLength_pos cap
    have hfuel := networkLayers_reluFuel_le n B
    have hfW := Nat.mul_le_mul_right (wordLength cap) hfuel
    have fW := Nat.le_mul_of_pos_right (reluBatchFuel n B) W
    have hKW : wordLength cap≤(n+1)*(B+1)*wordLength cap := by
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
    change r.elapsed≤0+10000*(n+1)*(B+1)*wordLength cap at cr
    change elapsed+0≤p.elapsed+r.elapsed+reluBatchFuel n B*(3*wordLength 1166) at crel
    rw [show wordLength 1166=11 from rfl] at crel
    change u.elapsed≤elapsed+700*wordLength cap at cu
    nlinarith only [cp,cr,crel,cu,hfW,fW,hKW]

end Autoformalization.ReLUQuadrature
