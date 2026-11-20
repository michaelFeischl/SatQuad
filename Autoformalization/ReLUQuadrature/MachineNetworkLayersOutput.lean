module

public import Autoformalization.ReLUQuadrature.MachineNetworkLayersAffine
public import Autoformalization.ReLUQuadrature.MachineNetworkLayersBounds
public import Autoformalization.ReLUQuadrature.MachineNetworkLayersPost

/-! Actual output-layer branch: complete affine generation and running exit without ReLU. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem machineSteps_networkLayers_output (tail : Program) (o : Oracle)
    {p n : ℕ+} {N B : ℕ} (layer : Layer p n 1) (wiring : Fin ((n : ℕ)*B) → Fin N)
    (s : MachineState) (E P f q W G cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (h0 : s.memory 0=E)
    (h15 : s.memory 15=P) (h17 : s.memory 17=q) (h20 : s.memory 20=B)
    (h8 : s.memory 8=N) (h12 : s.memory 12=G)
    (haddresses : ∀ i : Fin 13, s.memory (E+8+i.val)=
      (compilerAddressWords (compilerWorkspace E W B p))[i.val]'i.isLt)
    (hparams : ∀ i : Fin (0::layer.parameterWords).length,
      s.memory (P+i.val)=(0::layer.parameterWords)[i])
    (hE : 32≤E) (hP : 32≤P) (hparam : P+1+layer.parameterWords.length≤E)
    (hn : (n : ℕ)≤W) (hCG : (compilerWorkspace E W B p).gates≤G)
    (hq : q≤B) (hpB : (p : ℕ)≤B)
    (hGC : G+3*(layer.circuit q B).gateCount≤cap) (hNC : N+(layer.circuit q B).gateCount≤cap)
    (hinputs : ∀ i : Fin ((n : ℕ)*B),
      s.memory ((compilerWorkspace E W B p).inputWords+i.val)=(wiring i).val) :
    ∃ steps result, steps≤20000*(W^2*(B*(p : ℕ))) ∧
      machineSteps (networkLayersPrefix++tail) o steps s=some result ∧
      NetworkLayersPost s result (.output layer) f q B N E P W G (fun i => (wiring i).val) ∧
      result.elapsed≤s.elapsed+20000000*(W^2*(B*(p : ℕ)))*wordLength cap := by
  have hW : 0<W := lt_of_lt_of_le n.pos hn
  have hB : 0<B := lt_of_lt_of_le p.pos hpB
  obtain ⟨steps,r,hsteps,hr,rp,rwords,routputs,rcost⟩ := machineSteps_networkLayers_affine tail o
    layer wiring s E P 0 q W G cap hp hh h0 h15 h17 h20 h8 h12 haddresses hparams hE hP hparam
    hn hW hCG hq hpB (Nat.zero_le _) hGC hNC hinputs
  have hbranch := machineSteps_networkLayers_branch affineLayerPrefix
    (networkLayersPrepare++relocateProgram 1166 reluBatchPrefix++networkLayersRestore++tail)
    o r affineLayerPrefix_length rp.pc_eq rp.halted_eq
  let result := networkLayersBranchResult r
  have hrun : machineSteps (networkLayersPrefix++tail) o 1 r=some result := by
    simpa only [networkLayersPrefix,networkLayersBeforeRestore,networkLayersBeforeRelu,
      networkLayersBeforePrepare,List.append_assoc] using hbranch
  have hm (a : ℕ) : result.memory a=r.memory a := rfl
  have resultCost : result.elapsed=r.elapsed+40 := by
    simp only [result,networkLayersBranchResult,rp.tag_eq,show wordLength 0=1 from rfl]
  have hfuel := networkLayers_iteration_steps_le n 1 W B p steps hn hW hW hB p.pos hsteps
  refine ⟨steps+1,result,by omega,?_,?_,?_⟩
  · rw [machineSteps_add,hr,Option.bind_some]
    exact hrun
  · refine ⟨?_,rp.halted_eq,rp.base_eq,?_,?_,rp.width_eq,?_,?_,?_,?_,
      rp.input_eq,rp.answer_eq,rp.output_eq,rp.query_eq,rp.history_eq,?_⟩
    · simp only [result,networkLayersBranchResult,rp.tag_eq,ite_true]
    · change r.memory 15=P+(Layers.output layer).parameterWords.length
      have h:=rp.next_eq
      simp only [Layers.parameterWords,List.length_cons]
      omega
    · simpa only [result,networkLayersBranchResult,Layers.depth,Nat.sub_self,Nat.zero_mul,Nat.add_zero] using rp.scale_eq
    · simpa only [result,networkLayersBranchResult,Layers.output_circuit_gateCount] using rp.wire_eq
    · simpa only [result,networkLayersBranchResult,Layers.output_circuit_gateCount] using rp.gate_pointer_eq
    · intro i
      have hi : i.val<((layer.circuit q B).chain.spliceWords N (fun j => (wiring j).val)).length := by
        simpa only [Layers.output_circuit_spliceWords] using i.isLt
      simpa only [result,networkLayersBranchResult,Layers.output_circuit_spliceWords] using rwords ⟨i.val,hi⟩
    · intro i
      rw [Layers.output_circuit_output_index]
      have h:=routputs (BooleanCircuit.wordWire (0 : Fin 1) i)
      change r.memory ((compilerWorkspace E W B p).outputWords+(i.val+B*0))=_ at h
      simpa only [result,networkLayersBranchResult,BooleanCircuit.wordWire_val,Fin.val_zero,Nat.mul_zero,Nat.add_zero] using h
    · intro a ha he hw hg
      have layout : (compilerWorkspace E W B p).inputWords≤(compilerWorkspace E W B p).outputWords ∧
          (compilerWorkspace E W B p).outputWords+B≤(compilerWorkspace E W B p).gates ∧
          (compilerWorkspace E W B p).inputWords≤(compilerWorkspace E W B p).terms := by
        dsimp [compilerWorkspace]
        omega
      apply rp.memory_eq a ha (by omega) (by
        change a<(compilerWorkspace E W B p).outputWords ∨ (compilerWorkspace E W B p).outputWords+1*B≤a
        simp only [Nat.one_mul]
        omega) (by omega)
      simpa only [Layers.output_circuit_gateCount] using hg
  · rw [resultCost]
    have hbound:=networkLayers_iteration_cost_le n 1 W B p cap hn hW hW hB p.pos
    nlinarith only [rcost,hbound,Nat.zero_le (20000*(1+1)*(B+1)*wordLength cap)]

end Autoformalization.ReLUQuadrature
