module

public import Autoformalization.ReLUQuadrature.PrescribedProblemParser
public import Autoformalization.ReLUQuadrature.MachineArchitectureProductNetwork
import Mathlib.Tactic.Linarith

/-! Parse prescribed input and compute its actual architecture product from the resulting RAM. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def prescribedArchitectureBridge : Program := [.copy 30 5,.literal 5 32]

def prescribedArchitecturePrepared (s : MachineState) : MachineState :=
  { (s.write 30 (s.memory 5)).write 5 32 with
    pc:=50
    elapsed:=s.elapsed+50+wordLength (s.memory 5) }

def prescribedArchitectureSetup : Program :=
  prescribedProblemParserPrefix++prescribedArchitectureBridge

def prescribedArchitecturePrefix : Program :=
  prescribedArchitectureSetup++relocateProgram 50 architectureProductPrefix

theorem prescribedArchitectureSetup_length : prescribedArchitectureSetup.length=50 := by
  simp only [prescribedArchitectureSetup,prescribedProblemParserPrefix_length,List.length_append,
    prescribedArchitectureBridge,List.length_cons,List.length_nil]

theorem prescribedArchitecturePrefix_length : prescribedArchitecturePrefix.length=94 := by
  simp only [prescribedArchitecturePrefix,prescribedArchitectureSetup_length,
    architectureProductPrefix_length,List.length_append,relocateProgram,List.length_map]

theorem machineSteps_prescribedArchitectureBridge (tail : Program) (oracle : Oracle)
    (s : MachineState) (hp : s.pc=48) (hh : s.halted=false) :
    machineSteps (prescribedArchitectureSetup++tail) oracle 2 s=
      some (prescribedArchitecturePrepared s) := by
  simp [prescribedArchitectureSetup,prescribedArchitectureBridge,
    prescribedProblemParserPrefix,prescribedHeaderInstructions,networkParserPrefix,
    relocateProgram,Instruction.relocate,
    machineSteps,machineStep,hp,hh,prescribedArchitecturePrepared,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  omega

/-- The fixed prefix consumes only k and the network, retaining its original record end in register30. -/
theorem machineSteps_prescribedArchitecture (tail : Program) (oracle : Oracle)
    (Φ : Network) (k : ℕ) :
    ∃ steps result,
      steps≤210*Φ.S (Φ.chosenPrecision k) ∧
      machineSteps (prescribedArchitecturePrefix++tail) oracle steps
        (initialState (prescribedProblemEncoding Φ k))=some result ∧
      result.pc=94 ∧ result.halted=false ∧
      result.memory 0=0 ∧ result.memory 1=k ∧ result.memory 2=(Φ.p : ℕ) ∧
      result.memory 3=Φ.f.val ∧ result.memory 13=Φ.depth ∧
      result.memory 14=Φ.maxWidth ∧ result.memory 21=Φ.R ∧
      result.memory 30=32+Φ.layers.parameterWords.length ∧
      (∀ i : Fin Φ.layers.parameterWords.length,
        result.memory (32+i.val)=Φ.layers.parameterWords[i.val]) ∧
      result.input=[] ∧ result.answer=[] ∧ result.outputRev=[] ∧
      result.queryRev=[] ∧ result.queriesRev=[] ∧
      result.elapsed≤225000*Φ.S (Φ.chosenPrecision k)*wordLength (64*Φ.S (Φ.chosenPrecision k)) := by
  let suffix := prescribedArchitectureBridge++relocateProgram 50 architectureProductPrefix++tail
  obtain ⟨parsed,hparse,hpp,hph,hdata,hm,hk,hp,hf,hptime⟩ :=
    machineSteps_prescribedProblemParser suffix oracle Φ k
  let prepared := prescribedArchitecturePrepared parsed
  let localFrame : MachineState := {prepared with pc:=0,elapsed:=0}
  let S := Φ.S (Φ.chosenPrecision k)
  let W := wordLength (64*S)
  have hS : 0<S := Φ.S_pos _
  have hW : 0<W := wordLength_pos _
  have hheaders (i : Fin 4) : localFrame.memory i.val≤S := by
    have h0 : localFrame.memory 0=0 := hm
    have h1 : localFrame.memory 1=k := hk
    have h2 : localFrame.memory 2=(Φ.p : ℕ) := hp
    have h3 : localFrame.memory 3=Φ.f.val := hf
    have hkS : k≤S := by
      have hb := Φ.m_le_S (Φ.chosenPrecision k)
      have hc : Φ.chosenPrecision k=k+1+Nat.clog 2 Φ.R := rfl
      dsimp [S]; omega
    have hpS := Φ.p_le_S (Φ.chosenPrecision k)
    have hfS := (Nat.le_of_lt_succ Φ.f.isLt).trans hpS
    fin_cases i <;> simp only [h0,h1,h2,h3] <;> change _ ≤ S <;> omega
  have hram (i : Fin Φ.layers.parameterWords.length) :
      localFrame.memory (32+i.val)=Φ.layers.parameterWords[i.val] := by
    change (prepared.memory (32+i.val))=_
    simpa only [prepared,prescribedArchitecturePrepared,MachineState.write,
      show 32+i.val≠5 by omega,show 32+i.val≠30 by omega,↓reduceIte] using hdata.get i
  obtain ⟨n,scanned,hn,hscan,post,hscanCost⟩ :=
    machineSteps_architecture_product_network [] oracle localFrame Φ (Φ.chosenPrecision k)
      rfl hph rfl hheaders hram
  simp only [List.append_nil] at hscan
  obtain ⟨elapsed,hrel,hrelCost⟩ := machineSteps_relocate prescribedArchitectureSetup
    architectureProductPrefix tail 50 prescribedArchitectureSetup_length oracle n
    localFrame scanned hscan prepared.elapsed
  have hentry : localFrame.relocate 50 prepared.elapsed=prepared := rfl
  rw [hentry] at hrel
  let result := scanned.relocate 50 elapsed
  have hhead (i : Fin 4) : result.memory i.val=parsed.memory i.val := by
    calc
      _ = localFrame.memory i.val := post.headers_eq i
      _ = parsed.memory i.val := by
        simp only [localFrame,prepared,prescribedArchitecturePrepared,MachineState.write,
          show i.val≠5 by omega,show i.val≠30 by omega,↓reduceIte]
  have hmeta := post.parser_metadata
  have h30 : result.memory 30=32+Φ.layers.parameterWords.length := by
    rw [show result.memory 30=localFrame.memory 30 from
      post.memory_eq 30 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hdata.pointer
  refine ⟨(7+Φ.layers.parserSteps 1)+2+n,result,?_,?_,?_,post.halted_eq,
    (hhead ⟨0,by decide⟩).trans hm,(hhead ⟨1,by decide⟩).trans hk,
    (hhead ⟨2,by decide⟩).trans hp,(hhead ⟨3,by decide⟩).trans hf,
    hmeta.1.trans hdata.depth,hmeta.2.trans hdata.maxWidth,post.product_eq,h30,?_,
    post.input_eq.trans hdata.input,post.answer_eq.trans hdata.answer,
    post.output_eq.trans hdata.output,post.query_eq.trans hdata.query,
    post.history_eq.trans hdata.history,?_⟩
  · have hparseSteps := prescribedProblemParser_steps_le_S Φ k
    change n≤150*S at hn
    change 7+Φ.layers.parserSteps 1≤56*S at hparseSteps
    change 7+Φ.layers.parserSteps 1+2+n≤210*S
    omega
  · have hpRun : machineSteps (prescribedArchitecturePrefix++tail) oracle
        (7+Φ.layers.parserSteps 1) (initialState (prescribedProblemEncoding Φ k))=some parsed := by
      simpa only [prescribedArchitecturePrefix,prescribedArchitectureSetup,suffix,List.append_assoc] using hparse
    have hbRun : machineSteps (prescribedArchitecturePrefix++tail) oracle 2 parsed=some prepared := by
      simpa only [prescribedArchitecturePrefix,List.append_assoc] using
        machineSteps_prescribedArchitectureBridge (relocateProgram 50 architectureProductPrefix++tail)
          oracle parsed hpp hph
    rw [machineSteps_add,machineSteps_add,hpRun,Option.bind_some,hbRun,Option.bind_some]
    exact hrel
  · change 50+scanned.pc=94
    rw [post.pc_eq]
  · intro i
    exact (post.heap _ (by omega)).trans (hram i)
  · have hlen := Φ.parameterWords_length_le_S (Φ.chosenPrecision k)
    have hptr : parsed.memory 5≤64*S := by rw [hdata.pointer]; change Φ.layers.parameterWords.length≤7*S at hlen; omega
    have hptrW := wordLength_mono hptr
    have hSW := Nat.le_mul_of_pos_right S hW
    have hWS := Nat.le_mul_of_pos_left W hS
    have hSWpos := Nat.mul_pos hS hW
    change n≤150*S at hn
    change parsed.elapsed≤16000*S*W at hptime
    change scanned.elapsed≤0+201000*S*W at hscanCost
    change elapsed+0≤parsed.elapsed+50+wordLength (parsed.memory 5)+scanned.elapsed+
      n*(3*wordLength 50) at hrelCost
    rw [show wordLength 50=6 from rfl] at hrelCost
    change elapsed≤225000*S*W
    nlinarith only [hrelCost,hscanCost,hptime,hn,hptrW,hSW,hWS,hSWpos]

end Autoformalization.ReLUQuadrature
