module

public import Autoformalization.ReLUQuadrature.MachineThresholdBackendSteps

/-! Actual threshold compilation, full CNF serialization and final halt from source RAM. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem machineSteps_thresholdCNF (o : Oracle) {m k : ℕ}
    (c : BooleanCircuit m k) (s : MachineState) (E L R A cap : ℕ)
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
    (houtputs : ∀ i : Fin k, s.memory (R+i.val)=(c.thresholdLifted.outputs i).val) :
    ∃ steps result, steps≤210*k+47*c.thresholdCircuit.gateCount+62 ∧
      machineSteps thresholdCNFProgram o steps s=some result ∧
      machineRunFrom thresholdCNFProgram o steps s=some result ∧
      result.pc=334 ∧ result.halted=true ∧
      result.outputBits=s.outputBits++c.countingCNF.encode ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.queryRev=s.queryRev ∧
      result.queriesRev=s.queriesRev ∧
      result.elapsed≤s.elapsed+60000*(c.thresholdCircuit.gateCount+k+1)*wordLength cap+
        s.outputBits.length+c.countingCNF.encode.length := by
  have hrecordCap : A+3*c.gateCount+3+51*k≤cap := by
    rw [BooleanCircuit.thresholdCircuit_ramWords_length] at hGC
    omega
  obtain ⟨prepared,hprepare,post,prepareCost,pwire,pgate,pout,precords⟩ :=
    machineSteps_thresholdCompile_source (relocateProgram 250 acceptingCNFOutputPrefix++[.halt])
      o c s E L R A cap hp hh h0 h8 h12 h18 hE hm hk hL hA hmeta hLA hLR hRG
      hrecordCap (by omega) hrecords houtputs
  let localFrame := {prepared with pc:=0,elapsed:=0}
  obtain ⟨ns,serialized,hns,hserialize,spc,sh,sout,si,sa,sq,shist,sframe,serializeCost⟩ :=
    machineSteps_acceptingCNF_output [] o localFrame c.thresholdCircuit A cap rfl post.halted_eq
      post.primary_eq pwire pgate post.arena_eq pout (by omega) hGC hNC
      (fun i => precords i.val i.isLt)
  simp only [List.append_nil] at hserialize
  obtain ⟨elapsed,hrel,relCost⟩ := machineSteps_relocate thresholdCompilePrefix acceptingCNFOutputPrefix
    [.halt] 250 thresholdCompilePrefix_length o ns localFrame serialized hserialize prepared.elapsed
  have hentry : localFrame.relocate 250 prepared.elapsed=prepared := by
    change {prepared with pc:=250}=prepared
    rw [←post.pc_eq]
  rw [hentry] at hrel
  let emitted := serialized.relocate 250 elapsed
  have epc : emitted.pc=333 := by change 250+serialized.pc=333; omega
  have beforeOutput : localFrame.outputBits=s.outputBits := congrArg List.reverse post.output_buffer_eq
  have emittedOutput : emitted.outputBits=s.outputBits++c.countingCNF.encode :=
    sout.trans (congrArg (fun b => b++c.countingCNF.encode) beforeOutput)
  have outputLength : emitted.outputRev.length=s.outputBits.length+c.countingCNF.encode.length := by
    simpa only [MachineState.outputBits,List.length_reverse,List.length_append] using congrArg List.length emittedOutput
  let result := haltResult emitted
  have hhalt : machineSteps thresholdCNFProgram o 1 emitted=some result := by
    exact machineSteps_halt thresholdCNFBeforeHalt [] o emitted
      (epc.trans thresholdCNFBeforeHalt_length.symm) sh
  have hrun : machineSteps thresholdCNFProgram o ((210*k+42)+ns+1) s=some result := by
    have hprepare' : machineSteps thresholdCNFProgram o (210*k+42) s=some prepared := by
      simpa only [thresholdCNFProgram,thresholdCNFBeforeHalt,List.append_assoc] using hprepare
    have hserialize' : machineSteps thresholdCNFProgram o ns prepared=some emitted := by
      exact hrel
    rw [machineSteps_add,machineSteps_add,hprepare',Option.bind_some,hserialize',Option.bind_some]
    exact hhalt
  refine ⟨(210*k+42)+ns+1,result,by omega,hrun,machineRunFrom_of_steps _ _ _ _ _ hrun rfl,
    ?_,rfl,emittedOutput,si.trans post.input_eq,sa.trans post.answer_eq,
    sq.trans post.query_eq,shist.trans post.history_eq,?_⟩
  · change emitted.pc+1=334
    omega
  · have W := wordLength_pos cap
    have gW := Nat.mul_le_mul_left c.thresholdCircuit.gateCount W
    have kW := Nat.mul_le_mul_left k W
    change elapsed+0≤prepared.elapsed+serialized.elapsed+ns*(3*wordLength 250) at relCost
    change serialized.elapsed≤0+4000*(c.thresholdCircuit.gateCount+1)*wordLength cap at serializeCost
    rw [show wordLength 250=8 from rfl] at relCost
    change emitted.elapsed+1+wordLength emitted.pc+wordLength (emitted.pc+1)+emitted.outputRev.length≤_
    rw [epc,outputLength,show wordLength 333=9 from rfl,show wordLength (333+1)=9 from rfl]
    change elapsed+1+9+9+(s.outputBits.length+c.countingCNF.encode.length)≤_
    nlinarith only [prepareCost,serializeCost,relCost,hns,W,gW,kW]

end Autoformalization.ReLUQuadrature
