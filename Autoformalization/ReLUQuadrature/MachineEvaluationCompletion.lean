module

public import Autoformalization.ReLUQuadrature.MachineOutputSlice
public import Autoformalization.ReLUQuadrature.MachineCircuitCompletion
public import Autoformalization.ReLUQuadrature.SourceCircuitRecords

/-! The actual final source bit slice, circuit serialization and halt in one fixed program. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def evaluationCompletionProgram : Program :=
  outputSlicePrefix++relocateProgram 9 (circuitCompletionProgram [])

/-- The compiler's actual final scale equals the source output exponent after adding the last fraction. -/
theorem Network.finalScale_add_fraction (Φ : Network) (m : ℕ) :
    m+(Φ.depth-1)*Φ.f.val+Φ.f.val=m+Φ.depth*Φ.f.val := by
  have hd := Φ.depth_pos
  have h : Φ.depth-1+1=Φ.depth := by omega
  calc
    _ = m+(Φ.depth-1+1)*Φ.f.val := by simp [Nat.add_mul,Nat.add_assoc]
    _ = _ := by rw [h]

/-- All final instructions execute on the generated numerator records and full output word. -/
theorem machineSteps_evaluationCompletion (o : Oracle) (Φ : Network) (m k : ℕ) (hk : k ≤ m)
    (s : MachineState) (E G O cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (h0 : s.memory 0=E)
    (h8 : s.memory 8=(Φ.evaluationCircuit m k hk).wires)
    (h17 : s.memory 17=m+(Φ.depth-1)*Φ.f.val) (h20 : s.memory 20=Φ.B m)
    (hE : 32 ≤ E) (hG : 32 ≤ G) (hO : 32 ≤ O)
    (hm : s.memory E=m) (hkmem : s.memory (E+1)=k)
    (hf : s.memory (E+3)=Φ.f.val) (houtput : s.memory (E+9)=O)
    (hgate : s.memory (E+20)=G)
    (hEC : E+20 ≤ cap) (hOC : O+Φ.B m ≤ cap)
    (hGC : G+(Φ.evaluationCircuit m k hk).chain.ramWords.length ≤ cap)
    (hNC : (Φ.evaluationCircuit m k hk).wires+2 ≤ cap)
    (hrecords : ∀ i : Fin (Φ.evaluationCircuit m k hk).chain.ramWords.length,
      s.memory (G+i.val)=(Φ.evaluationCircuit m k hk).chain.ramWords[i.val])
    (houtputs : ∀ i : Fin (Φ.B m), s.memory (O+i.val)=((Φ.numeratorCircuit m).outputs i).val) :
    ∃ steps result, steps ≤ 19*(Φ.evaluationCircuit m k hk).gateCount+6*k+30 ∧
      machineSteps evaluationCompletionProgram o steps s=some result ∧
      result.pc=63 ∧ result.halted=true ∧
      result.outputBits=s.outputBits++(Φ.evaluationCircuit m k hk).encode ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.queryRev=s.queryRev ∧
      result.queriesRev=s.queriesRev ∧
      result.elapsed ≤ s.elapsed+3000*((Φ.evaluationCircuit m k hk).gateCount+k+1)*wordLength cap+
        s.outputBits.length := by
  let c := Φ.evaluationCircuit m k hk
  have hq := Φ.finalScale_add_fraction m
  have hd := Φ.output_exponent_le_B m
  obtain ⟨r,hr,rpc,rhalt,r18,rports,rm,ri,ra,ro,rq,rhist,rcost⟩ :=
    machineSteps_outputSlice_source (Φ.numeratorCircuit m)
      (relocateProgram 9 (circuitCompletionProgram [])) o s E Φ.f.val
      (m+(Φ.depth-1)*Φ.f.val) O m k cap (fun i => i.val)
      hp hh h0 h17 h20 hE hO hf houtput (by omega) (by omega) (by omega) hOC
      (fun i => by rw [spliceWireIndex_identity]; exact houtputs i)
  have kept (a : ℕ) (ha : 32 ≤ a) : r.memory a=s.memory a := rm a (by omega) (by omega) (by omega)
  have out : ∀ i : Fin k, r.memory (r.memory 18+i.val)=(c.outputs i).val := by
    intro i
    have h := rports i
    rw [spliceWireIndex_identity] at h
    have he : (BooleanCircuit.slice (Φ.B m) k
        (m+(Φ.depth-1)*Φ.f.val+Φ.f.val-k) (by omega)).compose (Φ.numeratorCircuit m)=c := by
      unfold c Network.evaluationCircuit
      congr 2
      omega
    rw [he] at h
    exact h
  let localFrame := {r with pc:=0,elapsed:=0}
  obtain ⟨ns,t,hns,ht,_,tpc,thalt,tout,ti,ta,tq,thist,tcost⟩ :=
    machineRunFrom_circuitCompletion c [] o localFrame E G (r.memory 18) cap rfl rhalt
      ((rm 0 (by decide) (by decide) (by decide)).trans h0)
      ((rm 8 (by decide) (by decide) (by decide)).trans h8) rfl hE
      ((kept E hE).trans hm) ((kept (E+1) (by omega)).trans hkmem)
      ((kept (E+20) (by omega)).trans hgate) hEC hG (by omega) hGC (by omega) hNC
      (fun i => (kept _ (by omega)).trans (hrecords i)) out
  obtain ⟨elapsed,hrel,relcost⟩ := machineSteps_relocate outputSlicePrefix
    (circuitCompletionProgram []) [] 9 outputSlicePrefix_length o ns localFrame t ht r.elapsed
  have hentry : localFrame.relocate 9 r.elapsed=r := by
    change {r with pc:=9}=r
    rw [←rpc]
  rw [hentry,List.append_nil] at hrel
  let result := t.relocate 9 elapsed
  have hrun : machineSteps evaluationCompletionProgram o (9+ns) s=some result := by
    rw [evaluationCompletionProgram,machineSteps_add,hr,Option.bind_some]
    exact hrel
  have rout : r.outputBits=s.outputBits := congrArg List.reverse ro
  refine ⟨9+ns,result,by change 9+ns ≤ 19*c.gateCount+6*k+30; omega,hrun,?_,thalt,?_,ti.trans ri,ta.trans ra,tq.trans rq,
    thist.trans rhist,?_⟩
  · change 9+t.pc=63
    omega
  · exact tout.trans (congrArg (fun bits => bits++c.encode) rout)
  · have W := wordLength_pos cap
    have stepsW := Nat.mul_le_mul_right (wordLength cap) hns
    change t.elapsed ≤ 0+2000*(c.gateCount+k+1)*wordLength cap+r.outputBits.length at tcost
    rw [rout] at tcost
    change elapsed+0 ≤ r.elapsed+t.elapsed+ns*(3*wordLength 9) at relcost
    rw [show wordLength 9=4 from rfl] at relcost
    change elapsed ≤ _
    have nsW := Nat.le_mul_of_pos_right ns W
    nlinarith only [rcost,tcost,relcost,stepsW,nsW,W]

end Autoformalization.ReLUQuadrature
