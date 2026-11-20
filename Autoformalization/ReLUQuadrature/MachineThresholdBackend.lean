module

public import Autoformalization.ReLUQuadrature.MachineThresholdBackendCNF

/-! Actual threshold generation followed by one counting call and exact rational output. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem machineSteps_thresholdCounting (o : Oracle) {m k : ℕ}
    (Φ : Network) (hprecision : k≤m) (c : BooleanCircuit m k) (s : MachineState) (E L R A cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (h0 : s.memory 0=E)
    (h8 : s.memory 8=c.thresholdLifted.wires)
    (h12 : s.memory 12=A+3*c.gateCount) (h18 : s.memory 18=R)
    (hE : 32≤E) (hm : s.memory E=m) (hk : s.memory (E+1)=k)
    (hL : s.memory (E+8)=L) (hA : s.memory (E+20)=A)
    (hmeta : E+21≤L) (hLA : L+k≤A) (hLR : L+k≤R)
    (hRG : R+k≤A+3*c.gateCount)
    (hGC : A+c.thresholdCircuit.chain.ramWords.length≤cap) (hNC : c.thresholdCircuit.wires+2≤cap)
    (hrecords : ∀ i (hi : i<c.thresholdLifted.chain.ramWords.length),
      s.memory (A+i)=c.thresholdLifted.chain.ramWords[i])
    (houtputs : ∀ i : Fin k, s.memory (R+i.val)=(c.thresholdLifted.outputs i).val)
    (hquery : s.queryRev=[])
    (hanswer : ∀ γ : CountingCNF, o.answer γ.encode=encodeNat γ.modelCount) :
    ∃ steps result, steps≤210*k+47*c.thresholdCircuit.gateCount+401*Φ.S m+61 ∧
      machineSteps thresholdCountingProgram o steps s=some result ∧
      machineRunFrom thresholdCountingProgram o steps s=some result ∧
      result.pc=425 ∧ result.halted=true ∧
      result.outputBits=s.outputBits++quadratureEncoding c.countingCNF m k ∧
      result.answer=[] ∧ result.input=s.input ∧
      result.queryRev.reverse=c.countingCNF.encode ∧
      result.queries=s.queries++[c.countingCNF.encode] ∧
      result.elapsed≤s.elapsed+60000*(c.thresholdCircuit.gateCount+k+1)*wordLength cap+
        100000*Φ.S m*wordLength (64*Φ.S m)+s.outputBits.length+
        2*c.countingCNF.encode.length+o.cost c.countingCNF.encode := by
  have hrecordCap : A+3*c.gateCount+3+51*k≤cap := by
    rw [BooleanCircuit.thresholdCircuit_ramWords_length] at hGC
    omega
  obtain ⟨prepared,hprepare,post,prepareCost,pwire,pgate,pout,precords⟩ :=
    machineSteps_thresholdCompile_source (relocateProgram 250 countingBackendProgram)
      o c s E L R A cap hp hh h0 h8 h12 h18 hE hm hk hL hA hmeta hLA hLR hRG
      hrecordCap (by omega) hrecords houtputs
  let localFrame := {prepared with pc:=0,elapsed:=0}
  obtain ⟨ns,counted,hns,hcount,_,cpc,ch,cout,ca,ci,cq,chist,countCost⟩ :=
    machineSteps_countingBackend o localFrame Φ m k hprecision c A cap rfl post.halted_eq
      post.grid_eq post.precision_eq (post.query_eq.trans hquery)
      post.primary_eq pwire pgate post.arena_eq pout (by omega) hGC hNC
      (fun i => precords i.val i.isLt) hanswer
  obtain ⟨elapsed,hrel,relCost⟩ := machineSteps_relocate thresholdCompilePrefix countingBackendProgram
    [] 250 thresholdCompilePrefix_length o ns localFrame counted hcount prepared.elapsed
  have hentry : localFrame.relocate 250 prepared.elapsed=prepared := by
    change {prepared with pc:=250}=prepared
    rw [←post.pc_eq]
  rw [hentry,List.append_nil] at hrel
  let result := counted.relocate 250 elapsed
  have hrun : machineSteps thresholdCountingProgram o ((210*k+42)+ns) s=some result := by
    rw [thresholdCountingProgram,machineSteps_add,hprepare,Option.bind_some]
    exact hrel
  have beforeOutput : localFrame.outputBits=s.outputBits := congrArg List.reverse post.output_buffer_eq
  have beforeHistory : localFrame.queries=s.queries := congrArg List.reverse post.history_eq
  refine ⟨(210*k+42)+ns,result,by omega,hrun,machineRunFrom_of_steps _ _ _ _ _ hrun ch,
    ?_,ch,?_,ca,ci.trans post.input_eq,cq,?_,?_⟩
  · change 250+counted.pc=425
    omega
  · exact cout.trans (congrArg (fun b => b++quadratureEncoding c.countingCNF m k) beforeOutput)
  · exact chist.trans (congrArg (fun q => q++[c.countingCNF.encode]) beforeHistory)
  · have W := wordLength_pos cap
    have gW := Nat.mul_le_mul_left c.thresholdCircuit.gateCount W
    have kW := Nat.mul_le_mul_left k W
    have WS := wordLength_pos (64*Φ.S m)
    have SW := Nat.mul_le_mul_left (Φ.S m) WS
    change elapsed+0≤prepared.elapsed+counted.elapsed+ns*(3*wordLength 250) at relCost
    change counted.elapsed≤0+4000*(c.thresholdCircuit.gateCount+1)*wordLength cap+
      80000*Φ.S m*wordLength (64*Φ.S m)+localFrame.outputBits.length+
      2*c.countingCNF.encode.length+o.cost c.countingCNF.encode at countCost
    rw [beforeOutput] at countCost
    rw [show wordLength 250=8 from rfl] at relCost
    change elapsed≤_
    nlinarith only [prepareCost,countCost,relCost,hns,W,gW,kW,SW]

end Autoformalization.ReLUQuadrature
