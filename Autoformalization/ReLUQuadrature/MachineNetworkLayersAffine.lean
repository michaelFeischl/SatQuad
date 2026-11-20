module

public import Autoformalization.ReLUQuadrature.MachineNetworkLayersSteps
public import Autoformalization.ReLUQuadrature.MachineNetworkLayersWordRecords
public import Autoformalization.ReLUQuadrature.MachineAffineLayer
public import Autoformalization.ReLUQuadrature.CompilerWorkspaceLayout
public import Autoformalization.ReLUQuadrature.CompilerAddressWords

/-! Consume actual workspace addresses and source tagged parameters in the network's affine phase. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def networkLayersAfterAffine : Program := [.branchZero 9 1234]++networkLayersPrepare++
  relocateProgram 1166 reluBatchPrefix++networkLayersRestore

theorem networkLayersPrefix_affine : networkLayersPrefix=affineLayerPrefix++networkLayersAfterAffine := by
  simp only [networkLayersPrefix,networkLayersBeforeRestore,networkLayersBeforeRelu,
    networkLayersBeforePrepare,networkLayersAfterAffine,List.append_assoc]

/-- All buffer separations are derived from the literal common workspace and actual source widths. -/
theorem machineSteps_networkLayers_affine (tail : Program) (o : Oracle)
    {p n d : ℕ+} {N B : ℕ} (layer : Layer p n d) (wiring : Fin ((n : ℕ)*B) → Fin N)
    (s : MachineState) (E P tag q W G cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (h0 : s.memory 0=E)
    (h15 : s.memory 15=P) (h17 : s.memory 17=q) (h20 : s.memory 20=B)
    (h8 : s.memory 8=N) (h12 : s.memory 12=G)
    (haddresses : ∀ i : Fin 13, s.memory (E+8+i.val)=
      (compilerAddressWords (compilerWorkspace E W B p))[i.val]'i.isLt)
    (hparams : ∀ i : Fin (tag::layer.parameterWords).length,
      s.memory (P+i.val)=(tag::layer.parameterWords)[i])
    (hE : 32≤E) (hP : 32≤P) (hparam : P+1+layer.parameterWords.length≤E)
    (hn : (n : ℕ)≤W) (hd : (d : ℕ)≤W)
    (hCG : (compilerWorkspace E W B p).gates≤G) (hq : q≤B) (hpB : (p : ℕ)≤B)
    (htag : tag≤cap) (hGC : G+3*(layer.circuit q B).gateCount≤cap)
    (hNC : N+(layer.circuit q B).gateCount≤cap)
    (hinputs : ∀ i : Fin ((n : ℕ)*B),
      s.memory ((compilerWorkspace E W B p).inputWords+i.val)=(wiring i).val) :
    ∃ steps result, steps≤8000*(d : ℕ)*((n : ℕ)+1)*(B*(p : ℕ)) ∧
      machineSteps (networkLayersPrefix++tail) o steps s=some result ∧
      AffineLayerPost s result layer (GateChain.inputs : GateChain N N) wiring
        E P tag q (compilerWorkspace E W B p).inputWords (compilerWorkspace E W B p).outputWords
        (compilerWorkspace E W B p).terms (compilerWorkspace E W B p).gates G ∧
      (∀ i : Fin ((layer.circuit q B).chain.spliceWords N (fun j => (wiring j).val)).length,
        result.memory (G+i.val)=((layer.circuit q B).chain.spliceWords N (fun j => (wiring j).val))[i.val]) ∧
      (∀ i : Fin ((d : ℕ)*B), result.memory ((compilerWorkspace E W B p).outputWords+i.val)=
        networkAffineRefs layer q B N (fun j => (wiring j).val) i) ∧
      result.elapsed≤s.elapsed+8000000*(d : ℕ)*((n : ℕ)+1)*(B*(p : ℕ))*wordLength cap := by
  let ws := compilerWorkspace E W B p
  obtain ⟨hel,hld,hdq,hqt,hto,hont,hntnu,hnusa,hsasb,hsba,hac⟩ :=
    compilerWorkspace_affine_layout E W B p n d hn hd
  have haddr (i : Fin 13) := haddresses i
  have hL : s.memory (E+8)=ws.inputWords := haddr ⟨0,by decide⟩
  have hD : s.memory (E+9)=ws.outputWords := haddr ⟨1,by decide⟩
  have hQ : s.memory (E+10)=ws.terms := haddr ⟨2,by decide⟩
  have hT : s.memory (E+11)=ws.accA := haddr ⟨3,by decide⟩
  have hO : s.memory (E+12)=ws.accB := haddr ⟨4,by decide⟩
  have hNT : s.memory (E+13)=ws.negT := haddr ⟨5,by decide⟩
  have hNU : s.memory (E+14)=ws.negU := haddr ⟨6,by decide⟩
  have hSA : s.memory (E+17)=ws.sumA := haddr ⟨9,by decide⟩
  have hSB : s.memory (E+18)=ws.sumB := haddr ⟨10,by decide⟩
  have hA : s.memory (E+19)=ws.magnitudeBits := haddr ⟨11,by decide⟩
  obtain ⟨steps,r,hsteps,hr,post,hcost⟩ := machineSteps_affineLayer (networkLayersAfterAffine++tail) o
    layer (GateChain.inputs : GateChain N N) wiring s E P tag q ws.inputWords ws.outputWords ws.terms
    ws.accA ws.accB ws.negT ws.negU ws.sumA ws.sumB ws.magnitudeBits ws.gates G cap
    hp hh h0 h15 h17 h20 h8 h12 hL hD hQ hT hO hNT hNU hSA hSB hA hparams hE hP hparam
    hel hld hdq hqt hto hont hntnu hnusa hsasb hsba (le_of_eq hac) hCG hq hpB htag hGC hNC hinputs
  refine ⟨steps,r,hsteps,?_,post,?_,?_,hcost⟩
  · simpa only [networkLayersPrefix_affine,List.append_assoc] using hr
  · intro i
    have hi : i.val<3*(layer.circuit q B).gateCount := by
      exact lt_of_lt_of_eq i.isLt (GateChain.spliceWords_length (layer.circuit q B).chain N (fun j => (wiring j).val))
    have h:=post.records_eq i.val hi
    rw [GateChain.inputs_splice_ramWords] at h
    simp only [GateChain.ramWords,GateChain.records,List.flatMap_nil,List.length_nil,Nat.zero_add] at h
    change ((layer.circuit q B).chain.spliceWords N (fun j => (wiring j).val))[i.val]?=some (r.memory (G+i.val)) at h
    rw [List.getElem?_eq_getElem i.isLt] at h
    exact (Option.some.inj h).symm
  · apply memory_words_of_wordWire
    intro i j
    have h:=post.outputs_eq i j
    rw [GateChain.splice_wire_val] at h
    exact h

end Autoformalization.ReLUQuadrature
