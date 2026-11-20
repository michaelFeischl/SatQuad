module

public import Autoformalization.ReLUQuadrature.MachineQuadratureCompilerSlice

/-! Real final slice and threshold backends, with all boundary premises derived from the source postcondition. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def quadratureCNFFinalProgram : Program := outputSlicePrefix++relocateProgram 9 thresholdCNFProgram

def quadratureFinalProgram : Program := outputSlicePrefix++relocateProgram 9 thresholdCountingProgram

theorem quadratureCNFFinalProgram_length : quadratureCNFFinalProgram.length=343 := by
  simp [quadratureCNFFinalProgram,outputSlicePrefix_length,thresholdCNFProgram_length]

theorem quadratureFinalProgram_length : quadratureFinalProgram.length=434 := by
  simp [quadratureFinalProgram,outputSlicePrefix_length,thresholdCountingProgram_length]

theorem machineSteps_quadratureCNFFinal_of_post (o : Oracle) (Φ : Network) (m k : ℕ) (hk : k≤m)
    (s : MachineState) (post : SourceCompilerPost Φ m k (m+k) 0 s) :
    ∃ fuel result, fuel≤14000*Φ.S m ∧ machineSteps quadratureCNFFinalProgram o fuel s=some result ∧
      result.pc=343 ∧ result.halted=true ∧ result.outputBits=(Φ.quadratureCNF m k hk).encode ∧
      result.input=[] ∧ result.answer=[] ∧ result.queryRev=[] ∧ result.queriesRev=[] ∧
      result.elapsed≤s.elapsed+20000000*Φ.S m*wordLength (1024*Φ.S m)+
        2*(Φ.quadratureCNF m k hk).encode.length := by
  let a := Φ.compilerWorkspace m
  let c := Φ.evaluationCircuit m k hk
  obtain ⟨hE,hmeta,hLA,hLR,hRA,hO,hEC,hOC⟩ := Φ.quadratureCompiler_layout m k hk
  obtain ⟨hGC,hNC⟩ := Φ.quadratureCompiler_caps m k hk
  obtain ⟨sliced,hslice,spost,s18,sliceCost⟩ := machineSteps_quadratureSourceSlice
    (relocateProgram 9 thresholdCNFProgram) o Φ m k hk s post
  have wire : sliced.memory 8=c.thresholdLifted.wires := by
    change sliced.memory 8=(Φ.evaluationCircuit m k hk).thresholdLifted.wires
    rw [BooleanCircuit.thresholdLifted_wires,Φ.evaluationCircuit_gateCount_eq m k hk]
    exact spost.wire_eq
  have gate : sliced.memory 12=a.gates+3*c.gateCount := by
    change sliced.memory 12=(Φ.compilerWorkspace m).gates+3*(Φ.evaluationCircuit m k hk).gateCount
    rw [Φ.evaluationCircuit_gateCount_eq m k hk]
    exact spost.gate_pointer_eq
  let localFrame := {sliced with pc:=0}
  obtain ⟨ns,t,hns,hex,_,tpc,th,tout,ti,ta,tq,thist,tcost⟩ := machineSteps_thresholdCNF o c localFrame
    a.metadata a.inputWords (a.outputWords+(Φ.B m-(m+Φ.depth*Φ.f.val))) a.gates (1024*Φ.S m)
    rfl spost.halted_eq spost.metadata_base_eq wire gate s18 hE
    (spost.metadata_eq 0) (spost.metadata_eq 1) (spost.metadata_eq 8) (spost.metadata_eq 20)
    hmeta hLA hLR (by dsimp only [a]; omega) hGC hNC (spost.counting_memory hk) (spost.counting_ports hk)
  obtain ⟨elapsed,hrel,relCost⟩ := machineSteps_relocate outputSlicePrefix thresholdCNFProgram []
    9 outputSlicePrefix_length o ns localFrame t hex sliced.elapsed
  have hentry : localFrame.relocate 9 sliced.elapsed=sliced := by
    change {sliced with pc:=9}=sliced
    rw [←spost.pc_eq]
  rw [hentry,List.append_nil] at hrel
  let result := t.relocate 9 elapsed
  have hrun : machineSteps quadratureCNFFinalProgram o (9+ns) s=some result := by
    rw [quadratureCNFFinalProgram,machineSteps_add,hslice,Option.bind_some]
    exact hrel
  have emptyOutput : localFrame.outputBits=[] := by
    change sliced.outputRev.reverse=[]
    rw [spost.output_eq,List.reverse_nil]
  have hs := Φ.S_pos m
  have hkS := hk.trans (Φ.m_le_S m)
  have hg : c.thresholdCircuit.gateCount≤275*Φ.S m := Φ.quadratureCompiler_gateCount_le m k hk
  have nfuel : ns≤14000*Φ.S m := by omega
  refine ⟨9+ns,result,by omega,hrun,?_,th,?_,ti.trans spost.input_eq,ta.trans spost.answer_eq,
    tq.trans spost.query_eq,thist.trans spost.history_eq,?_⟩
  · change 9+t.pc=343
    omega
  · change t.outputBits=c.countingCNF.encode
    simpa only [emptyOutput,List.nil_append] using tout
  · have W := wordLength_pos (1024*Φ.S m)
    have sw := Nat.le_mul_of_pos_right (Φ.S m) W
    have smallW := Nat.le_mul_of_pos_left (wordLength (1024*Φ.S m)) hs
    have gateWork := Nat.mul_le_mul_right (wordLength (1024*Φ.S m))
      (show c.thresholdCircuit.gateCount+k+1≤277*Φ.S m by omega)
    rw [emptyOutput,List.length_nil] at tcost
    change elapsed+sliced.elapsed≤sliced.elapsed+t.elapsed+ns*(3*wordLength 9) at relCost
    rw [show wordLength 9=4 from rfl] at relCost
    change t.elapsed≤sliced.elapsed+60000*(c.thresholdCircuit.gateCount+k+1)*wordLength (1024*Φ.S m)+
      0+c.countingCNF.encode.length at tcost
    change elapsed≤s.elapsed+20000000*Φ.S m*wordLength (1024*Φ.S m)+2*c.countingCNF.encode.length
    nlinarith only [sliceCost,tcost,relCost,gateWork,nfuel,sw,smallW,Nat.zero_le c.countingCNF.encode.length]

theorem machineSteps_quadratureFinal_of_post (o : Oracle) (Φ : Network) (m k : ℕ) (hk : k≤m)
    (s : MachineState) (post : SourceCompilerPost Φ m k (m+k) 0 s)
    (hanswer : ∀ γ : CountingCNF, o.answer γ.encode=encodeNat γ.modelCount) :
    ∃ fuel result, fuel≤14000*Φ.S m ∧ machineSteps quadratureFinalProgram o fuel s=some result ∧
      result.pc=434 ∧ result.halted=true ∧ result.outputBits=quadratureEncoding (Φ.quadratureCNF m k hk) m k ∧
      result.answer=[] ∧ result.input=[] ∧ result.queryRev.reverse=(Φ.quadratureCNF m k hk).encode ∧
      result.queries=[(Φ.quadratureCNF m k hk).encode] ∧
      result.elapsed≤s.elapsed+20000000*Φ.S m*wordLength (1024*Φ.S m)+
        2*(Φ.quadratureCNF m k hk).encode.length+o.cost (Φ.quadratureCNF m k hk).encode := by
  let a := Φ.compilerWorkspace m
  let c := Φ.evaluationCircuit m k hk
  obtain ⟨hE,hmeta,hLA,hLR,hRA,hO,hEC,hOC⟩ := Φ.quadratureCompiler_layout m k hk
  obtain ⟨hGC,hNC⟩ := Φ.quadratureCompiler_caps m k hk
  obtain ⟨sliced,hslice,spost,s18,sliceCost⟩ := machineSteps_quadratureSourceSlice
    (relocateProgram 9 thresholdCountingProgram) o Φ m k hk s post
  have wire : sliced.memory 8=c.thresholdLifted.wires := by
    change sliced.memory 8=(Φ.evaluationCircuit m k hk).thresholdLifted.wires
    rw [BooleanCircuit.thresholdLifted_wires,Φ.evaluationCircuit_gateCount_eq m k hk]
    exact spost.wire_eq
  have gate : sliced.memory 12=a.gates+3*c.gateCount := by
    change sliced.memory 12=(Φ.compilerWorkspace m).gates+3*(Φ.evaluationCircuit m k hk).gateCount
    rw [Φ.evaluationCircuit_gateCount_eq m k hk]
    exact spost.gate_pointer_eq
  let localFrame := {sliced with pc:=0}
  obtain ⟨ns,t,hns,hex,_,tpc,th,tout,ta,ti,tq,thist,tcost⟩ := machineSteps_thresholdCounting o Φ hk c localFrame
    a.metadata a.inputWords (a.outputWords+(Φ.B m-(m+Φ.depth*Φ.f.val))) a.gates (1024*Φ.S m)
    rfl spost.halted_eq spost.metadata_base_eq wire gate s18 hE
    (spost.metadata_eq 0) (spost.metadata_eq 1) (spost.metadata_eq 8) (spost.metadata_eq 20)
    hmeta hLA hLR (by dsimp only [a]; omega) hGC hNC (spost.counting_memory hk) (spost.counting_ports hk)
    spost.query_eq hanswer
  obtain ⟨elapsed,hrel,relCost⟩ := machineSteps_relocate outputSlicePrefix thresholdCountingProgram []
    9 outputSlicePrefix_length o ns localFrame t hex sliced.elapsed
  have hentry : localFrame.relocate 9 sliced.elapsed=sliced := by
    change {sliced with pc:=9}=sliced
    rw [←spost.pc_eq]
  rw [hentry,List.append_nil] at hrel
  let result := t.relocate 9 elapsed
  have hrun : machineSteps quadratureFinalProgram o (9+ns) s=some result := by
    rw [quadratureFinalProgram,machineSteps_add,hslice,Option.bind_some]
    exact hrel
  have emptyOutput : localFrame.outputBits=[] := by
    change sliced.outputRev.reverse=[]
    rw [spost.output_eq,List.reverse_nil]
  have emptyHistory : localFrame.queries=[] := by
    change sliced.queriesRev.reverse=[]
    rw [spost.history_eq,List.reverse_nil]
  have hs := Φ.S_pos m
  have hkS := hk.trans (Φ.m_le_S m)
  have hg : c.thresholdCircuit.gateCount≤275*Φ.S m := Φ.quadratureCompiler_gateCount_le m k hk
  have nfuel : ns≤14000*Φ.S m := by omega
  refine ⟨9+ns,result,by omega,hrun,?_,th,?_,ta,ti.trans spost.input_eq,tq,?_,?_⟩
  · change 9+t.pc=434
    omega
  · change t.outputBits=quadratureEncoding c.countingCNF m k
    simpa only [emptyOutput,List.nil_append] using tout
  · change t.queries=[c.countingCNF.encode]
    simpa only [emptyHistory,List.nil_append] using thist
  · have W := wordLength_pos (1024*Φ.S m)
    have sw := Nat.le_mul_of_pos_right (Φ.S m) W
    have smallW := Nat.le_mul_of_pos_left (wordLength (1024*Φ.S m)) hs
    have gateWork := Nat.mul_le_mul_right (wordLength (1024*Φ.S m))
      (show c.thresholdCircuit.gateCount+k+1≤277*Φ.S m by omega)
    have countWork := Nat.mul_le_mul_left (Φ.S m)
      (wordLength_mono (show 64*Φ.S m≤1024*Φ.S m by omega))
    rw [emptyOutput,List.length_nil] at tcost
    change elapsed+sliced.elapsed≤sliced.elapsed+t.elapsed+ns*(3*wordLength 9) at relCost
    rw [show wordLength 9=4 from rfl] at relCost
    change t.elapsed≤sliced.elapsed+60000*(c.thresholdCircuit.gateCount+k+1)*wordLength (1024*Φ.S m)+
      100000*Φ.S m*wordLength (64*Φ.S m)+0+2*c.countingCNF.encode.length+o.cost c.countingCNF.encode at tcost
    change elapsed≤s.elapsed+20000000*Φ.S m*wordLength (1024*Φ.S m)+
      2*c.countingCNF.encode.length+o.cost c.countingCNF.encode
    nlinarith only [sliceCost,tcost,relCost,gateWork,countWork,nfuel,sw,smallW]

end Autoformalization.ReLUQuadrature
