module

public import Autoformalization.ReLUQuadrature.MachineSourceCompiler
public import Autoformalization.ReLUQuadrature.MachineEvaluationCompletion

/-! One fixed program from the original network encoding to the exact encoded source circuit. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def circuitCompilerProgram : Program :=
  sourceCompilerPrefix++relocateProgram 1421 evaluationCompletionProgram

/-- Actual source bytes suffice for every layer, final output bit slice, serialization and halt. -/
theorem machineRun_circuitCompiler (o : Oracle) (Φ : Network) (m k : ℕ) (hk : k ≤ m) :
    ∃ fuel result, fuel ≤ 35000*Φ.S m ∧
      machineRun circuitCompilerProgram o fuel (problemEncoding Φ m k)=some result ∧
      result.halted=true ∧ result.outputBits=(Φ.evaluationCircuit m k hk).encode ∧
      result.queries=[] ∧ result.elapsed ≤ 40000000*Φ.S m*wordLength (1024*Φ.S m) := by
  obtain ⟨ns,s,hns,hs,post,scost⟩ := machineSteps_sourceCompiler
    (relocateProgram 1421 evaluationCompletionProgram) o Φ m k hk
  let c := Φ.evaluationCircuit m k hk
  let ws := Φ.compilerWorkspace m
  let cap := 1024*Φ.S m
  have hS := Φ.S_pos m
  have hmS := Φ.m_le_S m
  have hgS := Φ.evaluationCircuit_gateCount_le m k hk
  have hgate := Φ.compilerWorkspace_gates_le m
  have hEC : ws.metadata+20 ≤ cap := by
    have h : ws.metadata+20 ≤ ws.gates := by
      dsimp [ws,Network.compilerWorkspace,compilerWorkspace]
      omega
    change ws.gates ≤ 117*Φ.S m at hgate
    dsimp [cap]
    omega
  have hOG : ws.outputWords+Φ.B m ≤ ws.gates := by
    dsimp [ws,Network.compilerWorkspace,compilerWorkspace]
    omega
  have hOC : ws.outputWords+Φ.B m ≤ cap := by
    change ws.gates ≤ 117*Φ.S m at hgate
    dsimp [cap]
    omega
  have hGC : ws.gates+c.chain.ramWords.length ≤ cap := by
    rw [GateChain.ramWords_length]
    exact Φ.compilerWorkspace_gateArena_le m c.gateCount (by dsimp [c]; omega)
  have hNC : c.wires+2 ≤ cap := by
    have hw := c.chain.wireCount_eq
    change c.wires=m+c.gateCount at hw
    change c.gateCount ≤ 257*Φ.S m at hgS
    dsimp [cap]
    omega
  have hE : 32 ≤ ws.metadata := by dsimp [ws,Network.compilerWorkspace,compilerWorkspace]; omega
  have hG : 32 ≤ ws.gates := by dsimp [ws,Network.compilerWorkspace,compilerWorkspace]; omega
  have hO : 32 ≤ ws.outputWords := by dsimp [ws,Network.compilerWorkspace,compilerWorkspace]; omega
  have hwire : s.memory 8=c.wires := by
    rw [post.wire_eq,c.chain.wireCount_eq]
    rfl
  have hwords : (Φ.numeratorCircuit m).chain.spliceWords m (fun i => i.val)=c.chain.ramWords := by
    change (Φ.numeratorCircuit m).chain.spliceWords m (fun i => i.val)=(Φ.numeratorCircuit m).chain.ramWords
    simp only [GateChain.spliceWords,GateChain.spliceRecords_identity,GateChain.ramWords]
  have hrecords : ∀ i : Fin c.chain.ramWords.length,
      s.memory (ws.gates+i.val)=c.chain.ramWords[i.val] :=
    memory_reads_congr s.memory ws.gates _ _ hwords post.records_eq
  let localFrame := {s with pc:=0,elapsed:=0}
  obtain ⟨nt,t,hnt,ht,tpc,thalt,tout,ti,ta,tq,thist,tcost⟩ :=
    machineSteps_evaluationCompletion o Φ m k hk localFrame ws.metadata ws.gates ws.outputWords cap
      rfl post.halted_eq post.metadata_base_eq hwire post.scale_eq post.width_eq hE hG hO
      (post.metadata_eq 0) (post.metadata_eq 1) (post.metadata_eq 3)
      (post.metadata_eq 9) (post.metadata_eq 20) hEC hOC hGC hNC hrecords
      (fun i => by simpa only [spliceWireIndex_identity] using post.outputs_eq i)
  obtain ⟨elapsed,hrel,relcost⟩ := machineSteps_relocate sourceCompilerPrefix
    evaluationCompletionProgram [] 1421 sourceCompilerPrefix_length o nt localFrame t ht s.elapsed
  have hentry : localFrame.relocate 1421 s.elapsed=s := by
    change {s with pc:=1421}=s
    rw [←post.pc_eq]
  rw [hentry,List.append_nil] at hrel
  let result := t.relocate 1421 elapsed
  have hsteps : machineSteps circuitCompilerProgram o (ns+nt) (initialState (problemEncoding Φ m k))=some result := by
    rw [circuitCompilerProgram,machineSteps_add,hs,Option.bind_some]
    exact hrel
  have outnil : localFrame.outputBits=[] := by
    change s.outputRev.reverse=[]
    rw [post.output_eq]
    rfl
  have hr : machineRun circuitCompilerProgram o (ns+nt) (problemEncoding Φ m k)=some result :=
    machineRunFrom_of_steps _ _ _ _ _ hsteps thalt
  refine ⟨ns+nt,result,by omega,hr,thalt,?_,?_,?_⟩
  · change t.outputBits=(Φ.evaluationCircuit m k hk).encode
    simpa only [outnil,List.nil_append] using tout
  · change t.queriesRev.reverse=[]
    rw [thist]
    change s.queriesRev.reverse=[]
    rw [post.history_eq]
    rfl
  · have W := wordLength_pos cap
    have ntW := Nat.le_mul_of_pos_right nt W
    have nscale : nt ≤ 4919*Φ.S m := by omega
    have scale := Nat.mul_le_mul_right (wordLength cap) (show c.gateCount+k+1 ≤ 259*Φ.S m by dsimp [c]; omega)
    change t.elapsed ≤ 0+3000*(c.gateCount+k+1)*wordLength cap+localFrame.outputBits.length at tcost
    rw [outnil,List.length_nil,Nat.add_zero] at tcost
    change elapsed+0 ≤ s.elapsed+t.elapsed+nt*(3*wordLength 1421) at relcost
    rw [show wordLength 1421=11 from rfl] at relcost
    change elapsed ≤ _
    change s.elapsed ≤ 30000000*Φ.S m*wordLength cap at scost
    have nscaleW := Nat.mul_le_mul_right (wordLength cap) nscale
    nlinarith only [scost,tcost,relcost,ntW,scale,nscaleW]

end Autoformalization.ReLUQuadrature
