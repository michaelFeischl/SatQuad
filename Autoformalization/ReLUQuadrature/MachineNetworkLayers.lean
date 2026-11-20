module

public import Autoformalization.ReLUQuadrature.MachineNetworkLayersOutput
public import Autoformalization.ReLUQuadrature.MachineNetworkLayersHidden
public import Autoformalization.ReLUQuadrature.MachineNetworkLayersWiring

/-! Actual whole-network traversal from canonical parameter RAM and generated input references. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- The fixed loop executes every source layer; its emitted records are the literal existing circuit. -/
theorem machineSteps_networkLayers (tail : Program) (o : Oracle)
    {p n : ℕ+} (layers : Layers p n) {N B : ℕ} (wiring : Fin ((n : ℕ)*B) → Fin N)
    (s : MachineState) (E P f q W G cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (h0 : s.memory 0=E)
    (h15 : s.memory 15=P) (h17 : s.memory 17=q) (h20 : s.memory 20=B)
    (h8 : s.memory 8=N) (h12 : s.memory 12=G) (hf : s.memory (E+3)=f)
    (haddresses : ∀ i : Fin 13, s.memory (E+8+i.val)=
      (compilerAddressWords (compilerWorkspace E W B p))[i.val]'i.isLt)
    (hparams : ∀ i : Fin layers.parameterWords.length,
      s.memory (P+i.val)=layers.parameterWords[i.val])
    (hE : 32≤E) (hP : 32≤P) (hparam : P+layers.parameterWords.length≤E)
    (hmax : layers.maxWidth≤W) (hCG : (compilerWorkspace E W B p).gates≤G)
    (hbudget : q+layers.depth*f≤B) (hpB : (p : ℕ)≤B)
    (hGC : G+3*(layers.circuit f q B).gateCount≤cap) (hNC : N+(layers.circuit f q B).gateCount≤cap)
    (hinputs : ∀ i : Fin ((n : ℕ)*B),
      s.memory ((compilerWorkspace E W B p).inputWords+i.val)=(wiring i).val) :
    ∃ steps result, steps≤20000*layers.depth*(W^2*(B*(p : ℕ))) ∧
      machineSteps (networkLayersPrefix++tail) o steps s=some result ∧
      NetworkLayersPost s result layers f q B N E P W G (fun i => (wiring i).val) ∧
      result.elapsed≤s.elapsed+20000000*layers.depth*(W^2*(B*(p : ℕ)))*wordLength cap := by
  induction layers generalizing N P q G s with
  | output layer =>
    have hn := (Layers.output layer).inputWidth_le_maxWidth.trans hmax
    have hpar : P+1+layer.parameterWords.length≤E := by
      simpa only [Layers.parameterWords,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hparam
    have hq : q≤B := by simp only [Layers.depth,Nat.one_mul] at hbudget; omega
    obtain ⟨steps,r,hsteps,hr,post,hcost⟩ := machineSteps_networkLayers_output tail o layer wiring s
      E P f q W G cap hp hh h0 h15 h17 h20 h8 h12 haddresses hparams hE hP hpar hn hCG hq hpB
      (by simpa only [Layers.output_circuit_gateCount] using hGC)
      (by simpa only [Layers.output_circuit_gateCount] using hNC) hinputs
    exact ⟨steps,r,by simpa only [Layers.depth,Nat.mul_one] using hsteps,hr,post,
      by simpa only [Layers.depth,Nat.mul_one] using hcost⟩
  | @hidden n d layer rest ih =>
    let ws := compilerWorkspace E W B p
    let ag := (layer.circuit q B).gateCount
    let rg := (BooleanCircuit.reluBatch d B).gateCount
    let tg := (rest.circuit f (q+f) B).gateCount
    let nextP := P+1+layer.parameterWords.length
    let nextG := G+3*(ag+rg)
    have gc : ((Layers.hidden d layer rest).circuit f q B).gateCount=ag+rg+tg :=
      Layers.hidden_circuit_gateCount layer rest f q B
    have hlen : (Layers.hidden d layer rest).parameterWords.length=
        1+layer.parameterWords.length+rest.parameterWords.length := by
      simp only [Layers.parameterWords,List.length_cons,List.length_append]
      omega
    have hn := (Layers.hidden d layer rest).inputWidth_le_maxWidth.trans hmax
    have hd := (Layers.hiddenWidth_le_maxWidth d layer rest).trans hmax
    have htmax := (Layers.tail_maxWidth_le d layer rest).trans hmax
    have htdepth := rest.one_le_depth
    have hqf : q+f≤B := by
      simp only [Layers.depth,Nat.add_mul,Nat.one_mul] at hbudget
      omega
    have htbudget : q+f+rest.depth*f≤B := by
      simpa only [Layers.depth,Nat.add_mul,Nat.one_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hbudget
    have hheadParam : P+1+layer.parameterWords.length≤E := by rw [hlen] at hparam; omega
    have htailParam : nextP+rest.parameterWords.length≤E := by rw [hlen] at hparam; dsimp [nextP]; omega
    have hsplit := memory_reads_append s.memory P (1::layer.parameterWords) rest.parameterWords
      (by simpa only [Layers.parameterWords,List.cons_append,Fin.getElem_fin] using hparams)
    obtain ⟨ns,b,hns,hb,bp,bcost⟩ := machineSteps_networkLayers_hidden tail o layer wiring s E P f q W G cap
      hp hh h0 h15 h17 h20 h8 h12 hf haddresses hsplit.1 hE hP hheadParam hn hd hCG hqf hpB
      (by rw [gc] at hGC; dsimp [ag,rg,tg] at hGC ⊢; omega)
      (by rw [gc] at hNC; dsimp [ag,rg,tg] at hNC ⊢; omega) hinputs
    have hEL : E+64≤ws.inputWords := le_rfl
    have hLC : ws.inputWords≤ws.gates := by dsimp [ws,compilerWorkspace]; omega
    change ws.gates≤G at hCG
    have bmeta (off : ℕ) (hoff : off<32) : b.memory (E+off)=s.memory (E+off) := by
      apply bp.memory_eq _ (Or.inr (by omega)) (Or.inl (by omega))
      · change E+off<ws.inputWords ∨ ws.gates≤E+off
        exact Or.inl (by omega)
      · exact Or.inl (by omega)
    have bparams (i : Fin rest.parameterWords.length) :
        b.memory (nextP+i.val)=rest.parameterWords[i.val] := by
      have hi : nextP+i.val<E := by omega
      rw [bp.memory_eq _ (Or.inr (by dsimp [nextP]; omega)) (Or.inl (by omega))
        (Or.inl (by change nextP+i.val<ws.inputWords; omega)) (Or.inl (by omega))]
      have h:=hsplit.2 i
      simpa only [nextP,Fin.getElem_fin,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    let nextWiring := networkReluWiring layer q wiring
    have nextVals : (fun i => (nextWiring i).val)=networkReluRefs layer q B N (fun i => (wiring i).val) :=
      funext (networkReluWiring_val layer q wiring)
    obtain ⟨nt,t,hnt,ht,tp,tcost⟩ := ih nextWiring b nextP (q+f) nextG
      bp.pc_eq bp.halted_eq bp.metadata_eq bp.next_eq bp.scale_eq bp.width_eq bp.wire_eq bp.gate_pointer_eq
      ((bmeta 3 (by decide)).trans hf)
      (by intro i; simpa only [Nat.add_assoc] using (bmeta (8+i.val) (by omega)).trans (by simpa only [Nat.add_assoc] using haddresses i))
      bparams (by dsimp [nextP]; omega) htailParam htmax (by change ws.gates≤nextG; dsimp [nextG]; omega) htbudget
      (by rw [gc] at hGC; change G+3*(ag+rg+tg)≤cap at hGC; dsimp [nextG]; change G+3*(ag+rg)+3*tg≤cap; omega)
      (by rw [gc] at hNC; change N+(ag+rg+tg)≤cap at hNC; change N+ag+rg+tg≤cap; omega)
      (by intro i; rw [congrFun nextVals i]; exact bp.outputs_eq i)
    let xs := (layer.circuit q B).chain.spliceWords N (fun j => (wiring j).val) ++
      (BooleanCircuit.reluBatch d B).chain.spliceWords (N+ag) (networkAffineRefs layer q B N (fun j => (wiring j).val))
    let ys := (rest.circuit f (q+f) B).chain.spliceWords (N+ag+rg)
      (networkReluRefs layer q B N (fun j => (wiring j).val))
    have xlen : xs.length=3*(ag+rg) := by
      simp only [xs,List.length_append,GateChain.spliceWords_length]
      change 3*ag+3*rg=3*(ag+rg)
      omega
    have old (i : Fin xs.length) : t.memory (G+i.val)=xs[i.val] := by
      have hi : G+i.val<nextG := by have := i.isLt; dsimp [nextG]; omega
      rw [tp.memory_eq _ (Or.inr (by omega)) (Or.inr (by omega))
        (Or.inr (by change ws.gates≤G+i.val; omega)) (Or.inl hi)]
      exact bp.records_eq i
    have new : ∀ i : Fin ys.length, t.memory (G+xs.length+i.val)=ys[i.val] := by
      have he : (rest.circuit f (q+f) B).chain.spliceWords (N+ag+rg) (fun i => (nextWiring i).val)=ys := by
        rw [nextVals]
      have h := memory_reads_congr t.memory nextG _ ys he tp.records_eq
      intro i
      simpa only [xlen,nextG] using h i
    have whole := memory_reads_append_of_parts t.memory G xs ys old new
    refine ⟨ns+nt,t,?_,?_,?_,?_⟩
    · simp only [Layers.depth]
      nlinarith only [hns,hnt]
    · rw [machineSteps_add,hb,Option.bind_some]
      exact ht
    · refine ⟨tp.pc_eq,tp.halted_eq,tp.metadata_eq,?_,?_,tp.width_eq,?_,?_,?_,?_,
        tp.input_eq.trans bp.input_eq,tp.answer_eq.trans bp.answer_eq,
        tp.output_eq.trans bp.output_eq,tp.query_eq.trans bp.query_eq,tp.history_eq.trans bp.history_eq,?_⟩
      · have h:=tp.next_eq
        rw [hlen]
        dsimp [nextP] at h
        omega
      · have h:=tp.scale_eq
        have hm : (rest.depth-1)*f+f=rest.depth*f := by
          calc
            _ = ((rest.depth-1)+1)*f := by ring
            _ = rest.depth*f := by rw [Nat.sub_add_cancel htdepth]
        simp only [Layers.depth,Nat.add_sub_cancel]
        omega
      · have h:=tp.wire_eq
        rw [gc]
        change t.memory 8=N+ag+rg+tg at h
        omega
      · have h:=tp.gate_pointer_eq
        rw [gc]
        change t.memory 12=nextG+3*tg at h
        dsimp [nextG] at h
        omega
      · apply memory_reads_congr t.memory G (xs++ys) _ ?_ whole
        rw [Layers.hidden_circuit_spliceWords]
      · intro i
        rw [Layers.hidden_circuit_output_index]
        simpa only [nextVals,ag,rg] using tp.outputs_eq i
      · intro a ha he hw hg
        rw [gc] at hg
        rw [tp.memory_eq a ha he hw (by change a<nextG ∨ nextG+3*tg≤a; dsimp [nextG]; omega)]
        exact bp.memory_eq a ha he hw (by change a<G ∨ G+3*(ag+rg)≤a; omega)
    · simp only [Layers.depth]
      nlinarith only [bcost,tcost]

end Autoformalization.ReLUQuadrature
