module

public import Autoformalization.ReLUQuadrature.MachineNumeratorOutput
public import Autoformalization.ReLUQuadrature.MachineDenominator
public import Autoformalization.ReLUQuadrature.MachineHalt
public import Autoformalization.ReLUQuadrature.Semantics.QuadratureEncoding
public import Autoformalization.ReLUQuadrature.QuadratureWorkspaceBounds
import Mathlib.Tactic.Linarith

/-! Complete rational output from the actual count answer, including final halt and flush. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Both streamed words followed by a single actual halt. -/
def rationalOutputPrefix : Program :=
  numeratorOutputPrefix++relocateProgram 71 denominatorPrefix

def rationalOutputProgram (tail : Program) : Program := rationalOutputPrefix++(.halt::tail)

theorem rationalOutputPrefix_length : rationalOutputPrefix.length=90 := by
  simp only [rationalOutputPrefix,List.length_append,relocateProgram,List.length_map,
    numeratorOutputPrefix_length,denominatorPrefix_length]

/-- The literal closed program computes both words from the real answer and source precision headers. -/
theorem machineRunFrom_rationalOutput (tail : Program) (oracle : Oracle) (s : MachineState)
    (count m k N : ℕ) (rest : List Bool) (hpc : s.pc=0) (hh : s.halted=false)
    (hm : s.memory 0=m) (hk : s.memory 1=k) (ha : s.answer=encodeNat count++rest)
    (hcap : 32+(count.bits.length+m+2)≤N) :
    ∃ steps result,
      steps≤100*(count.bits.length+m+1)+8*(m+k+1)+17 ∧
      machineSteps (rationalOutputProgram tail) oracle steps s=some result ∧
      machineRunFrom (rationalOutputProgram tail) oracle steps s=some result ∧
      result.pc=91 ∧ result.halted=true ∧
      result.outputBits=s.outputBits++(encodeNat (2*count+2^m)++encodeNat (2^(m+k+1))) ∧
      result.answer=rest ∧ result.input=s.input ∧ result.queryRev=s.queryRev ∧
      result.queriesRev=s.queriesRev ∧
      result.elapsed≤s.elapsed+20000*(count.bits.length+m+1)*wordLength N+
        2000*(m+k+2)*wordLength (m+k+3)+15+s.outputBits.length+
        (encodeNat (2*count+2^m)).length+(encodeNat (2^(m+k+1))).length := by
  obtain ⟨steps,num,hsteps,hnum,hnpc,hnh,hno,hna,hni,hnq,hnhist,hnmem,hncost⟩ :=
    machineSteps_numeratorOutput (relocateProgram 71 denominatorPrefix++(.halt::tail))
      oracle s count m N rest hpc hh hm ha hcap
  have hn0 : num.memory 0=m := by
    rw [hnmem 0 (by omega) (by omega) (by omega) (by omega) (by omega),
      storeWordsMemory_outside _ _ _ _ (Or.inl (by decide))]
    exact hm
  have hn1 : num.memory 1=k := by
    rw [hnmem 1 (by omega) (by omega) (by omega) (by omega) (by omega),
      storeWordsMemory_outside _ _ _ _ (Or.inl (by decide))]
    exact hk
  let localFrame : MachineState := {num with pc:=0,elapsed:=0}
  obtain ⟨den,hd,hdpc,hdh,hdo,hdi,hda,hdq,hdhist,hdmem,hdcost⟩ :=
    machineSteps_denominator [] oracle localFrame rfl hnh
  simp only [List.append_nil] at hd
  have hl0 : localFrame.memory 0=m := hn0
  have hl1 : localFrame.memory 1=k := hn1
  rw [hl0,hl1] at hd hdo hdcost
  obtain ⟨elapsed,hrel,hcost⟩ := machineSteps_relocate numeratorOutputPrefix denominatorPrefix
    (.halt::tail) 71 numeratorOutputPrefix_length oracle (8*(m+k+1)+16)
      localFrame den hd num.elapsed
  have hentry : localFrame.relocate 71 num.elapsed=num := by
    change {num with pc:=71}=num
    rw [← hnpc]
  rw [hentry] at hrel
  let beforeHalt := den.relocate 71 elapsed
  have hp : beforeHalt.pc=rationalOutputPrefix.length := by
    change 71+den.pc=rationalOutputPrefix.length
    rw [hdpc,rationalOutputPrefix_length]
  have hh' : beforeHalt.halted=false := hdh
  have hexec : machineSteps (rationalOutputProgram tail) oracle (steps+(8*(m+k+1)+16)) s=
      some beforeHalt := by
    rw [machineSteps_add]
    have hn : machineSteps (rationalOutputProgram tail) oracle steps s=some num := by
      simpa only [rationalOutputProgram,rationalOutputPrefix,List.append_assoc] using hnum
    rw [hn,Option.bind_some]
    exact hrel
  have hout : beforeHalt.outputBits=s.outputBits++
      (encodeNat (2*count+2^m)++encodeNat (2^(m+k+1))) := by
    change den.outputBits=_
    rw [hdo]
    change num.outputBits++_=_
    rw [hno,List.append_assoc]
  have hdc : elapsed≤num.elapsed+2000*(m+k+2)*wordLength (m+k+3) := by
    change elapsed+0≤num.elapsed+den.elapsed+(8*(m+k+1)+16)*(3*wordLength 71) at hcost
    change den.elapsed≤0+1000*(m+k+2)*wordLength (m+k+3) at hdcost
    rw [show wordLength 71=7 from rfl] at hcost
    have hw := wordLength_pos (m+k+3)
    have hmw := Nat.le_mul_of_pos_right (m+k+2) hw
    nlinarith only [hcost,hdcost,hw,hmw]
  have hfinal : machineSteps (rationalOutputProgram tail) oracle (steps+(8*(m+k+1)+16)+1) s=
      some (haltResult beforeHalt) := by
    rw [machineSteps_add,hexec,Option.bind_some]
    exact machineSteps_halt rationalOutputPrefix tail oracle beforeHalt hp hh'
  refine ⟨steps+(8*(m+k+1)+16)+1,haltResult beforeHalt,by omega,hfinal,
    machineRunFrom_of_steps _ _ _ _ _ hfinal rfl,
    ?_,rfl,hout,?_,?_,?_,?_,?_⟩
  · change beforeHalt.pc+1=91
    rw [hp,rationalOutputPrefix_length]
  · exact hda.trans hna
  · exact hdi.trans hni
  · exact hdq.trans hnq
  · exact hdhist.trans hnhist
  · have hlen : beforeHalt.outputRev.length=s.outputBits.length+
        (encodeNat (2*count+2^m)).length+(encodeNat (2^(m+k+1))).length := by
      have h := congrArg List.length hout
      simpa only [MachineState.outputBits,List.length_reverse,List.length_append,Nat.add_assoc] using h
    change elapsed+1+wordLength beforeHalt.pc+wordLength (beforeHalt.pc+1)+
      beforeHalt.outputRev.length≤_
    rw [hp,rationalOutputPrefix_length,hlen,
      show wordLength 90=7 from rfl,show wordLength (90+1)=7 from rfl]
    omega

/-- Source-scale specialization for the actual counting CNF, with all workspace bounds discharged. -/
theorem machineRunFrom_rationalOutput_source (tail : Program) (oracle : Oracle) (s : MachineState)
    (Φ : Network) (m k : ℕ) (hk : k≤m) (c : BooleanCircuit m k) (rest : List Bool)
    (hpc : s.pc=0) (hh : s.halted=false) (hm : s.memory 0=m) (hkmem : s.memory 1=k)
    (ha : s.answer=encodeNat c.countingCNF.modelCount++rest) :
    ∃ steps result,
      steps≤400*Φ.S m ∧
      machineSteps (rationalOutputProgram tail) oracle steps s=some result ∧
      machineRunFrom (rationalOutputProgram tail) oracle steps s=some result ∧
      result.pc=91 ∧ result.halted=true ∧
      result.outputBits=s.outputBits++quadratureEncoding c.countingCNF m k ∧
      result.answer=rest ∧ result.input=s.input ∧ result.queryRev=s.queryRev ∧
      result.queriesRev=s.queriesRev ∧
      result.elapsed≤s.elapsed+65000*Φ.S m*wordLength (64*Φ.S m)+s.outputBits.length := by
  have hcap := countNumerator_heap_le_scale Φ m k hk c
  rw [numeratorInitialBits_length] at hcap
  obtain ⟨steps,r,hs,hexact,hr,hp,hh',ho,ha',hi,hq,hist,hcost⟩ :=
    machineRunFrom_rationalOutput tail oracle s c.countingCNF.modelCount m k (64*Φ.S m)
      rest hpc hh hm hkmem ha hcap
  have hb := countNumerator_work_le_scale Φ m k hk c
  have hd := denominator_counter_le_scale Φ m k hk
  have hS := Φ.S_pos m
  have hW := wordLength_pos (64*Φ.S m)
  have hSW := Nat.le_mul_of_pos_right (Φ.S m) hW
  have hn := countNumerator_cost_le_scale Φ m k 20000 hk c
  have hden := denominator_cost_le_scale Φ m k hk
  have hlen := quadratureOutput_length_le_scale Φ m k hk c
  simp only [quadratureEncoding,List.length_append] at hlen
  refine ⟨steps,r,by omega,hexact,hr,hp,hh',ho,ha',hi,hq,hist,?_⟩
  nlinarith only [hcost,hn,hden,hlen,hS,hW,hSW]

end Autoformalization.ReLUQuadrature
