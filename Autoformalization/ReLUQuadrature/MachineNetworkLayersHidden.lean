module

public import Autoformalization.ReLUQuadrature.MachineNetworkLayersAffine
public import Autoformalization.ReLUQuadrature.MachineNetworkLayersBounds

/-! One actual hidden affine/ReLU iteration with exact source record concatenation. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

structure NetworkLayersHiddenPost {p n d : ℕ+} (before after : MachineState) (layer : Layer p n d)
    (f q B N E P W G : ℕ) (wiring : Fin ((n : ℕ)*B) → ℕ) : Prop where
  pc_eq : after.pc=0
  halted_eq : after.halted=false
  metadata_eq : after.memory 0=E
  next_eq : after.memory 15=P+1+layer.parameterWords.length
  scale_eq : after.memory 17=q+f
  width_eq : after.memory 20=B
  wire_eq : after.memory 8=N+(layer.circuit q B).gateCount+(BooleanCircuit.reluBatch d B).gateCount
  gate_pointer_eq : after.memory 12=G+3*((layer.circuit q B).gateCount+(BooleanCircuit.reluBatch d B).gateCount)
  records_eq : ∀ i : Fin ((layer.circuit q B).chain.spliceWords N wiring ++
      (BooleanCircuit.reluBatch d B).chain.spliceWords (N+(layer.circuit q B).gateCount)
        (networkAffineRefs layer q B N wiring)).length,
    after.memory (G+i.val)=((layer.circuit q B).chain.spliceWords N wiring ++
      (BooleanCircuit.reluBatch d B).chain.spliceWords (N+(layer.circuit q B).gateCount)
        (networkAffineRefs layer q B N wiring))[i.val]
  outputs_eq : ∀ i : Fin ((d : ℕ)*B),
    after.memory ((compilerWorkspace E W B p).inputWords+i.val)=networkReluRefs layer q B N wiring i
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ a, (a=0 ∨ 32≤a) → (a<E+32 ∨ E+54≤a) →
    (a<(compilerWorkspace E W B p).inputWords ∨ (compilerWorkspace E W B p).gates≤a) →
    (a<G ∨ G+3*((layer.circuit q B).gateCount+(BooleanCircuit.reluBatch d B).gateCount)≤a) →
    after.memory a=before.memory a

theorem machineSteps_networkLayers_hidden (tail : Program) (o : Oracle)
    {p n d : ℕ+} {N B : ℕ} (layer : Layer p n d) (wiring : Fin ((n : ℕ)*B) → Fin N)
    (s : MachineState) (E P f q W G cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (h0 : s.memory 0=E)
    (h15 : s.memory 15=P) (h17 : s.memory 17=q) (h20 : s.memory 20=B)
    (h8 : s.memory 8=N) (h12 : s.memory 12=G) (hf : s.memory (E+3)=f)
    (haddresses : ∀ i : Fin 13, s.memory (E+8+i.val)=
      (compilerAddressWords (compilerWorkspace E W B p))[i.val]'i.isLt)
    (hparams : ∀ i : Fin (1::layer.parameterWords).length,
      s.memory (P+i.val)=(1::layer.parameterWords)[i])
    (hE : 32≤E) (hP : 32≤P) (hparam : P+1+layer.parameterWords.length≤E)
    (hn : (n : ℕ)≤W) (hd : (d : ℕ)≤W) (hCG : (compilerWorkspace E W B p).gates≤G)
    (hq : q+f≤B) (hpB : (p : ℕ)≤B)
    (hGC : G+3*((layer.circuit q B).gateCount+(BooleanCircuit.reluBatch d B).gateCount)≤cap)
    (hNC : N+(layer.circuit q B).gateCount+(BooleanCircuit.reluBatch d B).gateCount≤cap)
    (hinputs : ∀ i : Fin ((n : ℕ)*B),
      s.memory ((compilerWorkspace E W B p).inputWords+i.val)=(wiring i).val) :
    ∃ steps result, steps≤20000*(W^2*(B*(p : ℕ))) ∧
      machineSteps (networkLayersPrefix++tail) o steps s=some result ∧
      NetworkLayersHiddenPost s result layer f q B N E P W G (fun i => (wiring i).val) ∧
      result.elapsed≤s.elapsed+20000000*(W^2*(B*(p : ℕ)))*wordLength cap := by
  let ws := compilerWorkspace E W B p
  change ws.gates≤G at hCG
  have hW : 0<W := lt_of_lt_of_le n.pos hn
  have hB : 0<B := lt_of_lt_of_le p.pos hpB
  obtain ⟨hel,hlo,hom,hmc⟩ := compilerWorkspace_relu_layout E W B p d hd
  change E+64≤ws.inputWords at hel
  change ws.inputWords+(d : ℕ)*B≤ws.outputWords at hlo
  change ws.outputWords+(d : ℕ)*B≤ws.mask at hom
  change ws.mask+B≤ws.gates at hmc
  have hLQ : ws.inputWords≤ws.terms := by dsimp [ws,compilerWorkspace]; omega
  have hdB := Nat.le_mul_of_pos_right (d : ℕ) hB
  have hgate : G≤cap := by omega
  obtain ⟨steps,a,hsteps,ha,ap,awords,aoutputs,acost⟩ := machineSteps_networkLayers_affine tail o
    layer wiring s E P 1 q W G cap hp hh h0 h15 h17 h20 h8 h12 haddresses hparams hE hP hparam
    hn hd hCG (by omega) hpB (by omega) (by omega) (by omega) hinputs
  change AffineLayerPost s a layer (GateChain.inputs : GateChain N N) wiring E P 1 q
    ws.inputWords ws.outputWords ws.terms ws.gates G at ap
  have ameta (off : ℕ) (hoff : off<32) : a.memory (E+off)=s.memory (E+off) := by
    apply ap.memory_eq _ (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
  have hbranch := machineSteps_networkLayers_branch affineLayerPrefix
    (networkLayersPrepare++relocateProgram 1166 reluBatchPrefix++networkLayersRestore++tail)
    o a affineLayerPrefix_length ap.pc_eq ap.halted_eq
  let b := networkLayersBranchResult a
  have hb : machineSteps (networkLayersPrefix++tail) o 1 a=some b := by
    simpa only [networkLayersPrefix,networkLayersBeforeRestore,networkLayersBeforeRelu,
      networkLayersBeforePrepare,List.append_assoc] using hbranch
  have bpc : b.pc=1146 := by simp only [b,networkLayersBranchResult,ap.tag_eq,ite_false,show ¬(1=0) by decide]
  have bcost : b.elapsed=a.elapsed+40 := by
    simp only [b,networkLayersBranchResult,ap.tag_eq,show wordLength 1=1 from rfl]
  let awiring : Fin ((d : ℕ)*B) → Fin (N+(layer.circuit q B).gateCount) := fun i =>
    ((GateChain.inputs : GateChain N N).splice (layer.circuit q B).chain wiring).2 ((layer.circuit q B).outputs i)
  have awvals : (fun i => (awiring i).val)=networkAffineRefs layer q B N (fun i => (wiring i).val) := by
    funext i
    exact GateChain.splice_wire_val _ _ _ _
  have hreg (off : Fin 13) := haddresses off
  have bL : b.memory (E+8)=ws.inputWords := (ameta 8 (by decide)).trans (hreg ⟨0,by decide⟩)
  have bO : b.memory (E+9)=ws.outputWords := (ameta 9 (by decide)).trans (hreg ⟨1,by decide⟩)
  have bM : b.memory (E+16)=ws.mask := (ameta 16 (by decide)).trans (hreg ⟨8,by decide⟩)
  have rg : (BooleanCircuit.reluBatch d B).gateCount=(d : ℕ)*(if B=0 then 0 else B+1) :=
    BooleanCircuit.reluBatch_gateCount_eq d B
  have rg3 : 3*(d : ℕ)*(if B=0 then 0 else B+1)=3*(BooleanCircuit.reluBatch d B).gateCount := by
    rw [Nat.mul_assoc,←rg]
  obtain ⟨u,hu,up,urecords,uoutputs,ucost⟩ := machineSteps_networkLayers_relu tail o
    (GateChain.inputs : GateChain (N+(layer.circuit q B).gateCount) (N+(layer.circuit q B).gateCount))
    d B awiring b E (P+1+layer.parameterWords.length) q f ws.inputWords ws.outputWords ws.mask
    (G+3*(layer.circuit q B).gateCount) cap bpc ap.halted_eq ap.base_eq ap.next_eq ap.scale_eq
    ap.output_width_eq ap.width_eq ap.wire_eq ap.gate_pointer_eq ((ameta 3 (by decide)).trans hf)
    bL bO bM hE hel hlo hom (by omega) (by omega) (by omega) (by omega)
    (by rw [rg3]; omega) (by rw [←rg]; omega)
    (by intro i; change a.memory (ws.outputWords+i.val)=(awiring i).val; rw [congrFun awvals i]; exact aoutputs i)
  have upWire : u.memory 8=N+(layer.circuit q B).gateCount+(BooleanCircuit.reluBatch d B).gateCount := by
    simpa only [←rg] using up.wire_eq
  have upGate : u.memory 12=G+3*((layer.circuit q B).gateCount+(BooleanCircuit.reluBatch d B).gateCount) := by
    have h:=up.gate_pointer_eq
    rw [rg3] at h
    omega
  have oldRecords (i : Fin ((layer.circuit q B).chain.spliceWords N (fun j => (wiring j).val)).length) :
      u.memory (G+i.val)=((layer.circuit q B).chain.spliceWords N (fun j => (wiring j).val))[i.val] := by
    have hi : i.val<3*(layer.circuit q B).gateCount :=
      lt_of_lt_of_eq i.isLt (GateChain.spliceWords_length _ _ _)
    rw [up.memory_eq _ (by omega) (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inr (by omega)) (Or.inl (by omega))]
    exact awords i
  have newRecords : ∀ i : Fin ((BooleanCircuit.reluBatch d B).chain.spliceWords
      (N+(layer.circuit q B).gateCount) (networkAffineRefs layer q B N (fun j => (wiring j).val))).length,
      u.memory (G+3*(layer.circuit q B).gateCount+i.val)=
        ((BooleanCircuit.reluBatch d B).chain.spliceWords (N+(layer.circuit q B).gateCount)
          (networkAffineRefs layer q B N (fun j => (wiring j).val)))[i.val] := by
    rw [GateChain.inputs_splice_ramWords] at urecords
    simp only [GateChain.ramWords,GateChain.records,List.flatMap_nil,List.nil_append,awvals] at urecords
    exact memory_reads_of_list_eq_ofFn _ _ _ _ urecords
  have fuelBound := networkLayers_iteration_steps_le n d W B p steps hn hd hW hB p.pos hsteps
  refine ⟨steps+1+(20+reluBatchFuel d B+7),u,fuelBound,?_,?_,?_⟩
  · rw [machineSteps_add,machineSteps_add,ha,Option.bind_some,hb,Option.bind_some]
    exact hu
  · refine ⟨up.pc_eq,up.halted_eq,up.metadata_eq,up.next_eq,up.scale_eq,up.width_eq,upWire,upGate,?_,?_,
      up.input_eq.trans ap.input_eq,up.answer_eq.trans ap.answer_eq,up.output_eq.trans ap.output_eq,
      up.query_eq.trans ap.query_eq,up.history_eq.trans ap.history_eq,?_⟩
    · apply memory_reads_append_of_parts _ _ _ _ oldRecords
      simpa only [GateChain.spliceWords_length,BooleanCircuit.gateCount] using newRecords
    · apply memory_words_of_wordWire
      intro i j
      have h:=uoutputs i j
      rw [GateChain.splice_wire_val] at h
      simp only [awvals] at h
      simpa only [Nat.mul_comm,networkReluRefs] using h
    · intro a ha he hw hg
      change a<ws.inputWords ∨ ws.gates≤a at hw
      rcases ha with rfl|ha
      · exact up.metadata_eq.trans h0.symm
      · rw [up.memory_eq a ha (by omega) (by omega) (by omega) (by rw [rg3]; omega)]
        exact ap.memory_eq a (Or.inr ha) (by omega) (by omega) (by omega) (by omega)
  · rw [bcost] at ucost
    have hbound:=networkLayers_iteration_cost_le n d W B p cap hn hd hW hB p.pos
    nlinarith only [acost,ucost,hbound]

end Autoformalization.ReLUQuadrature
