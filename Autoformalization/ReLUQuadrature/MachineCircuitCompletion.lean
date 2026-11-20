module

public import Autoformalization.ReLUQuadrature.MachineCircuitOutputSetupSteps
public import Autoformalization.ReLUQuadrature.MachineCircuitOutput

/-! Actual circuit serialization and halt, with controls read and derived from compiler RAM. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def circuitCompletionProgram (tail : Program) : Program :=
  circuitOutputSetupPrefix++relocateProgram 8 (circuitOutputProgram [])++tail

theorem circuitOutputSetupResult_memory (s : MachineState) (E m k G N a : ℕ)
    (h0 : a≠0) (h1 : a≠1) (h4 : a≠4) (h16 : a≠16) (h17 : a≠17) :
    (circuitOutputSetupResult s E m k G N).memory a=s.memory a := by
  simp [circuitOutputSetupResult,MachineState.write,h0,h1,h4,h16,h17]

theorem circuitOutputSetupCost_le (E m k G N cap : ℕ) (hEC : E+20 ≤ cap)
    (hm : m ≤ cap) (hk : k ≤ cap) (hG : G ≤ cap) (hN : N ≤ cap) :
    circuitOutputSetupCost E m k G N ≤ 200*wordLength cap := by
  have W := wordLength_pos cap
  have wE := wordLength_mono (show E ≤ cap by omega)
  have wE1 := wordLength_mono (show E+1 ≤ cap by omega)
  have wE20 := wordLength_mono hEC
  have wm := wordLength_mono hm
  have wk := wordLength_mono hk
  have wG := wordLength_mono hG
  have wN := wordLength_mono hN
  unfold circuitOutputSetupCost
  omega

/-- The gate count is computed by subtraction from the actual wire counter before serialization. -/
theorem machineRunFrom_circuitCompletion {m k : ℕ} (c : BooleanCircuit m k)
    (tail : Program) (o : Oracle) (s : MachineState) (E G O cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (h0 : s.memory 0=E)
    (h8 : s.memory 8=c.wires) (h18 : s.memory 18=O)
    (hE : 32 ≤ E) (hm : s.memory E=m) (hk : s.memory (E+1)=k) (hG : s.memory (E+20)=G)
    (hEC : E+20 ≤ cap) (hGB : 32 ≤ G) (hOB : 32 ≤ O)
    (hGE : G+c.chain.ramWords.length ≤ cap) (hOE : O+k ≤ cap) (hNC : c.wires+2 ≤ cap)
    (hrecords : ∀ i : Fin c.chain.ramWords.length, s.memory (G+i.val)=c.chain.ramWords[i.val])
    (houtputs : ∀ i : Fin k, s.memory (O+i.val)=(c.outputs i).val) :
    ∃ steps result, steps ≤ 19*c.gateCount+6*k+21 ∧
      machineSteps (circuitCompletionProgram tail) o steps s=some result ∧
      machineRunFrom (circuitCompletionProgram tail) o steps s=some result ∧
      result.pc=54 ∧ result.halted=true ∧ result.outputBits=s.outputBits++c.encode ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.queryRev=s.queryRev ∧
      result.queriesRev=s.queriesRev ∧
      result.elapsed ≤ s.elapsed+2000*(c.gateCount+k+1)*wordLength cap+s.outputBits.length := by
  let prepared := circuitOutputSetupResult s E m k G c.wires
  have pm (a : ℕ) (ha : 32 ≤ a) : prepared.memory a=s.memory a :=
    circuitOutputSetupResult_memory s E m k G c.wires a (by omega) (by omega) (by omega) (by omega) (by omega)
  have wireCount : c.wires=m+c.gateCount := c.chain.wireCount_eq
  have p0 : prepared.memory 0=m := by simp [prepared,circuitOutputSetupResult,MachineState.write]
  have p1 : prepared.memory 1=k := by simp [prepared,circuitOutputSetupResult,MachineState.write]
  have p16 : prepared.memory 16=c.gateCount := by
    simp only [prepared,circuitOutputSetupResult,MachineState.write,↓reduceIte]
    omega
  have p17 : prepared.memory 17=G := by simp [prepared,circuitOutputSetupResult,MachineState.write]
  have p18 : prepared.memory 18=O := by simp [prepared,circuitOutputSetupResult,MachineState.write,h18]
  let localFrame := {prepared with pc:=0,elapsed:=0}
  obtain ⟨steps,r,hsteps,hr,_,rpc,rhalt,rout,ri,ra,rq,rhist,_,rcost⟩ :=
    machineRunFrom_circuitOutput c [] o localFrame G O cap rfl hh p0 p1 p16 p17 p18
      hGB hOB hGE hOE hNC
      (fun i => (pm _ (by omega)).trans (hrecords i))
      (fun i => (pm _ (by omega)).trans (houtputs i))
  obtain ⟨elapsed,hrel,relcost⟩ := machineSteps_relocate circuitOutputSetupPrefix (circuitOutputProgram [])
    tail 8 circuitOutputSetupPrefix_length o steps localFrame r hr prepared.elapsed
  have hentry : localFrame.relocate 8 prepared.elapsed=prepared := rfl
  rw [hentry] at hrel
  let result := r.relocate 8 elapsed
  have hrun : machineSteps (circuitCompletionProgram tail) o (8+steps) s=some result := by
    rw [circuitCompletionProgram,List.append_assoc,machineSteps_add,
      machineSteps_circuitOutput_setup (relocateProgram 8 (circuitOutputProgram [])++tail) o s
        E m k G c.wires hp hh h0 h8 hE hm hk hG,Option.bind_some]
    exact hrel
  have halted : result.halted=true := rhalt
  refine ⟨8+steps,result,by omega,hrun,machineRunFrom_of_steps _ _ _ _ _ hrun halted,
    ?_,halted,rout,ri,ra,rq,rhist,?_⟩
  · change 8+r.pc=54
    omega
  · have setupCost := circuitOutputSetupCost_le E m k G c.wires cap hEC (by omega) (by omega) (by omega) (by omega)
    have W := wordLength_pos cap
    have stepW := Nat.le_mul_of_pos_right steps W
    have totalW := Nat.mul_le_mul_right (wordLength cap) hsteps
    change r.elapsed ≤ 0+1000*(c.gateCount+k+1)*wordLength cap+s.outputBits.length at rcost
    change elapsed+0 ≤ s.elapsed+circuitOutputSetupCost E m k G c.wires+r.elapsed+
      steps*(3*wordLength 8) at relcost
    rw [show wordLength 8=4 from rfl] at relcost
    change elapsed ≤ _
    nlinarith only [setupCost,rcost,relcost,stepW,totalW,W]

end Autoformalization.ReLUQuadrature
