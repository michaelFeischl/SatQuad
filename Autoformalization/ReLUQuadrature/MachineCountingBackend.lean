module

public import Autoformalization.ReLUQuadrature.MachineOracleOutput
public import Autoformalization.ReLUQuadrature.MachineAcceptingCNFQuery
import Mathlib.Tactic.Linarith

/-! Actual gate-record serialization, one counting call, and rational output. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Fixed backend; the earlier compiler must produce its actual threshold-circuit RAM and metadata. -/
def countingBackendProgram : Program :=
  acceptingCNFQueryPrefix++relocateProgram 83 oracleOutputProgram

theorem countingBackendProgram_length : countingBackendProgram.length=175 := by
  simp only [countingBackendProgram,List.length_append,relocateProgram,List.length_map,
    acceptingCNFQueryPrefix_length,oracleOutputProgram_length]

/-- Prepared actual source records are serialized, counted exactly once, and consumed by real output code. -/
theorem machineSteps_countingBackend (oracle : Oracle) (s : MachineState) (Φ : Network)
    (m k : ℕ) (hk : k≤m) (c : BooleanCircuit m k) (pointer cap : ℕ)
    (hpc : s.pc=0) (hh : s.halted=false) (hm : s.memory 0=m) (hkmem : s.memory 1=k)
    (hq : s.queryRev=[])
    (hprimary : s.memory 16=m+k) (hwires : s.memory 17=c.thresholdCircuit.wires)
    (hgates : s.memory 18=c.thresholdCircuit.gateCount) (hptr : s.memory 19=pointer)
    (hout : s.memory 20=(c.thresholdCircuit.outputs 0).val)
    (hp : 32≤pointer) (hcap : pointer+c.thresholdCircuit.chain.ramWords.length≤cap)
    (hwirecap : c.thresholdCircuit.wires+2≤cap)
    (hmem : ∀ i : Fin c.thresholdCircuit.chain.ramWords.length,
      s.memory (pointer+i.val)=c.thresholdCircuit.chain.ramWords[i.val])
    (hanswer : ∀ γ : CountingCNF, oracle.answer γ.encode=encodeNat γ.modelCount) :
    ∃ steps result,
      steps≤47*c.thresholdCircuit.gateCount+19+401*Φ.S m ∧
      machineSteps countingBackendProgram oracle steps s=some result ∧
      machineRunFrom countingBackendProgram oracle steps s=some result ∧
      result.pc=175 ∧ result.halted=true ∧
      result.outputBits=s.outputBits++quadratureEncoding c.countingCNF m k ∧
      result.answer=[] ∧ result.input=s.input ∧
      result.queryRev.reverse=c.countingCNF.encode ∧ result.queries=s.queries++[c.countingCNF.encode] ∧
      result.elapsed≤s.elapsed+4000*(c.thresholdCircuit.gateCount+1)*wordLength cap+
        80000*Φ.S m*wordLength (64*Φ.S m)+s.outputBits.length+
        2*c.countingCNF.encode.length+oracle.cost c.countingCNF.encode := by
  obtain ⟨qsteps,queried,hqs,hquery,hqp,hqh,hqq,hqi,hqa,hqo,hqhist,hqmem,hqcost⟩ :=
    machineSteps_acceptingCNF_query (relocateProgram 83 oracleOutputProgram) oracle s
      c.thresholdCircuit pointer cap hpc hh hprimary hwires hgates hptr hout hp hcap hwirecap hmem
  have hqm : queried.memory 0=m := (hqmem 0 (by decide)).trans hm
  have hqk : queried.memory 1=k := (hqmem 1 (by decide)).trans hkmem
  have hencoded : queried.queryRev.reverse=c.countingCNF.encode := by
    simpa only [BooleanCircuit.countingCNF,hq,List.reverse_nil,List.nil_append] using hqq
  let localFrame : MachineState := {queried with pc:=0,elapsed:=0}
  obtain ⟨steps,r,hs,hex,_,hrp,hrh,hro,hra,hri,hrq,hrhist,hrcost⟩ :=
    machineSteps_oracleOutput oracle localFrame Φ m k hk c rfl hqh hqm hqk hencoded hanswer
  obtain ⟨elapsed,hrel,hcost⟩ := machineSteps_relocate acceptingCNFQueryPrefix oracleOutputProgram
    [] 83 acceptingCNFQueryPrefix_length oracle steps localFrame r hex queried.elapsed
  have hentry : localFrame.relocate 83 queried.elapsed=queried := by
    change {queried with pc:=83}=queried
    rw [← hqp]
  rw [hentry,List.append_nil] at hrel
  let result := r.relocate 83 elapsed
  have hsteps : machineSteps countingBackendProgram oracle (qsteps+steps) s=some result := by
    rw [countingBackendProgram,machineSteps_add,hquery,Option.bind_some]
    exact hrel
  have hhalt : result.halted=true := hrh
  have ho : localFrame.outputBits=s.outputBits := congrArg List.reverse hqo
  have hhist : localFrame.queries=s.queries := congrArg List.reverse hqhist
  refine ⟨qsteps+steps,result,by omega,hsteps,machineRunFrom_of_steps _ _ _ _ _ hsteps hhalt,
    ?_,hhalt,?_,hra,?_,?_,?_,?_⟩
  · change 83+r.pc=175
    rw [hrp]
  · change r.outputBits=_
    rw [hro,ho]
  · exact hri.trans hqi
  · change r.queryRev.reverse=_
    rw [hrq]
    exact hencoded
  · change r.queries=_
    rw [hrhist,hhist]
  · have hW := wordLength_pos (64*Φ.S m)
    have hSW := Nat.le_mul_of_pos_right (Φ.S m) hW
    change elapsed+0≤queried.elapsed+r.elapsed+steps*(3*wordLength 83) at hcost
    change r.elapsed≤0+67000*Φ.S m*wordLength (64*Φ.S m)+localFrame.outputBits.length+
      2*c.countingCNF.encode.length+oracle.cost c.countingCNF.encode at hrcost
    rw [ho] at hrcost
    rw [show wordLength 83=7 from rfl] at hcost
    change elapsed≤_
    nlinarith only [hqcost,hcost,hrcost,hs,hSW]

end Autoformalization.ReLUQuadrature
