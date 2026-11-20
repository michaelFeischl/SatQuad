module

public import Autoformalization.ReLUQuadrature.MachineRationalOutput
public import Autoformalization.ReLUQuadrature.MachineOracleCall
import Mathlib.Tactic.Linarith

/-! One actual counting call followed by complete rational output and halt. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- A fixed program; the caller has already constructed the actual query and precision headers. -/
def oracleOutputProgram : Program :=
  oracleCallPrefix++relocateProgram 1 (rationalOutputProgram [])

theorem oracleOutputProgram_length : oracleOutputProgram.length=92 := by
  simp only [oracleOutputProgram,List.length_append,relocateProgram,List.length_map,
    rationalOutputProgram,rationalOutputPrefix_length,oracleCallPrefix,List.length_cons,List.length_nil]

/-- The caller's actual query is counted once and its real answer is converted into the exact quadrature output. -/
theorem machineSteps_oracleOutput (oracle : Oracle) (s : MachineState) (Φ : Network)
    (m k : ℕ) (hk : k≤m) (c : BooleanCircuit m k)
    (hpc : s.pc=0) (hh : s.halted=false) (hm : s.memory 0=m) (hkmem : s.memory 1=k)
    (hq : s.queryRev.reverse=c.countingCNF.encode)
    (hanswer : ∀ γ : CountingCNF, oracle.answer γ.encode=encodeNat γ.modelCount) :
    ∃ steps result,
      steps≤401*Φ.S m ∧
      machineSteps oracleOutputProgram oracle steps s=some result ∧
      machineRunFrom oracleOutputProgram oracle steps s=some result ∧
      result.pc=92 ∧ result.halted=true ∧
      result.outputBits=s.outputBits++quadratureEncoding c.countingCNF m k ∧
      result.answer=[] ∧ result.input=s.input ∧ result.queryRev=s.queryRev ∧
      result.queries=s.queries++[c.countingCNF.encode] ∧
      result.elapsed≤s.elapsed+67000*Φ.S m*wordLength (64*Φ.S m)+s.outputBits.length+
        2*c.countingCNF.encode.length+oracle.cost c.countingCNF.encode := by
  obtain ⟨called,hcall,hcp,hch,hcm,hci,hco,hcq,hca,hchist,hccost⟩ :=
    machineSteps_oracleCall_counting (relocateProgram 1 (rationalOutputProgram []))
      oracle s c.countingCNF hpc hh hq hanswer
  let localFrame : MachineState := {called with pc:=0,elapsed:=0}
  have hm' : localFrame.memory 0=m := by change called.memory 0=m; rw [hcm,hm]
  have hk' : localFrame.memory 1=k := by change called.memory 1=k; rw [hcm,hkmem]
  have ha' : localFrame.answer=encodeNat c.countingCNF.modelCount++[] := by
    simpa only [List.append_nil] using hca
  obtain ⟨steps,r,hs,hex,_,hrpc,hrh,hro,hra,hri,hrq,hrhist,hrcost⟩ :=
    machineRunFrom_rationalOutput_source [] oracle localFrame Φ m k hk c [] rfl hch hm' hk' ha'
  obtain ⟨elapsed,hrel,hcost⟩ := machineSteps_relocate oracleCallPrefix (rationalOutputProgram [])
    [] 1 rfl oracle steps localFrame r hex called.elapsed
  have hentry : localFrame.relocate 1 called.elapsed=called := by
    change {called with pc:=1}=called
    rw [← hcp]
  rw [hentry,List.append_nil] at hrel
  let result := r.relocate 1 elapsed
  have hsteps : machineSteps oracleOutputProgram oracle (1+steps) s=some result := by
    rw [oracleOutputProgram,machineSteps_add,hcall,Option.bind_some]
    exact hrel
  have hhalt : result.halted=true := hrh
  have ho : localFrame.outputBits=s.outputBits := congrArg List.reverse hco
  have hS := Φ.S_pos m
  have hW := wordLength_pos (64*Φ.S m)
  have hSW := Nat.le_mul_of_pos_right (Φ.S m) hW
  refine ⟨1+steps,result,by omega,hsteps,machineRunFrom_of_steps _ _ _ _ _ hsteps hhalt,
    ?_,hhalt,?_,hra,?_,?_,?_,?_⟩
  · change 1+r.pc=92
    rw [hrpc]
  · change r.outputBits=_
    rw [hro,ho]
  · exact hri.trans hci
  · exact hrq.trans hcq
  · change r.queries=_
    change r.queriesRev.reverse=_
    rw [hrhist]
    exact hchist
  · have hlen := countAnswer_length_le_scale Φ m k hk c
    change elapsed+0≤called.elapsed+r.elapsed+steps*(3*wordLength 1) at hcost
    change r.elapsed≤0+65000*Φ.S m*wordLength (64*Φ.S m)+localFrame.outputBits.length at hrcost
    rw [ho] at hrcost
    rw [show wordLength 1=1 from rfl,hccost] at hcost
    change elapsed≤_
    nlinarith only [hcost,hrcost,hs,hlen,hS,hW,hSW]

end Autoformalization.ReLUQuadrature
