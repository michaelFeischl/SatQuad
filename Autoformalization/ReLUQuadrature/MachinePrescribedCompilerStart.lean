module

public import Autoformalization.ReLUQuadrature.CompilerGridPost
public import Autoformalization.ReLUQuadrature.MachinePrescribedCompilerWorkspace
public import Autoformalization.ReLUQuadrature.MachineCountingGridLaunch

/-! Actual prescribed-precision source encoding to first-layer entry, including all grid gate and reference writes. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def prescribedCompilerStartPrefix : Program := prescribedCompilerWorkspacePrefix++relocateProgram 206 countingGridLaunchPrefix

theorem prescribedCompilerStartPrefix_length : prescribedCompilerStartPrefix.length=241 := by
  simp [prescribedCompilerStartPrefix,prescribedCompilerWorkspacePrefix_length,countingGridLaunchPrefix_length]

/-- The complete first-layer frame is produced from encoded input by one uniform program. -/
theorem machineSteps_prescribedCompilerStart (tail : Program) (o : Oracle) (Φ : Network) (k : ℕ) :
    ∃ steps result, steps ≤ 450*Φ.S (Φ.chosenPrecision k) ∧
      machineSteps (prescribedCompilerStartPrefix++tail) o steps (initialState (prescribedProblemEncoding Φ k))=some result ∧
      CompilerGridPost Φ (Φ.chosenPrecision k) k ((Φ.chosenPrecision k)+k) 241 result ∧
      result.elapsed ≤ 500000*Φ.S (Φ.chosenPrecision k)*wordLength (1024*Φ.S (Φ.chosenPrecision k)) := by
  have hk : k ≤ Φ.chosenPrecision k := by
    change k ≤ k+1+Nat.clog 2 Φ.R
    omega
  obtain ⟨ns,s,hns,hs,spost,scost⟩ :=
    machineSteps_prescribedCompilerWorkspace (relocateProgram 206 countingGridLaunchPrefix++tail) o Φ k
  let ws := Φ.compilerWorkspace (Φ.chosenPrecision k)
  let cap := 1024*Φ.S (Φ.chosenPrecision k)
  have hS := Φ.S_pos (Φ.chosenPrecision k)
  have hB := Φ.B_le_S (Φ.chosenPrecision k)
  have hm := Φ.m_le_S (Φ.chosenPrecision k)
  have hmb : (Φ.chosenPrecision k) ≤ Φ.B (Φ.chosenPrecision k) := by have h := Φ.input_width_le_B (Φ.chosenPrecision k); omega
  have hG := Φ.compilerWorkspace_gates_le (Φ.chosenPrecision k)
  have hE : 32 ≤ ws.metadata := by dsimp [ws,Network.compilerWorkspace,compilerWorkspace]; omega
  have hEI : ws.metadata+64=ws.inputWords := by rfl
  have hIG : ws.inputWords+Φ.B (Φ.chosenPrecision k) ≤ ws.gates := by
    dsimp [ws,Network.compilerWorkspace,compilerWorkspace]
    omega
  have hGC : ws.gates+3 ≤ cap := by change ws.gates ≤ 117*Φ.S (Φ.chosenPrecision k) at hG; dsimp [cap]; omega
  have hEC : ws.metadata ≤ cap := by omega
  have hNC : (Φ.chosenPrecision k)+k+1 ≤ cap := by dsimp [cap]; omega
  let localFrame := {s with pc:=0,elapsed:=0}
  obtain ⟨r,hr,post,rcost⟩ := machineSteps_countingGridLaunch [] o localFrame (Φ.chosenPrecision k) k (Φ.B (Φ.chosenPrecision k))
    ws.inputWords ws.gates ws.metadata cap rfl spost.halted_eq spost.m_eq spost.k_eq spost.width_eq
    spost.input_pointer_eq spost.gate_pointer_eq spost.metadata_base_eq hk hmb (by omega) (by omega) hIG hGC hNC hEC
  simp only [List.append_nil] at hr
  let fuel := 5*(Φ.B (Φ.chosenPrecision k)-(Φ.chosenPrecision k))+6*(Φ.chosenPrecision k)+26
  have fuelBound : fuel ≤ 37*Φ.S (Φ.chosenPrecision k) := by dsimp [fuel]; omega
  obtain ⟨elapsed,hrel,relcost⟩ := machineSteps_relocate prescribedCompilerWorkspacePrefix countingGridLaunchPrefix tail 206
    prescribedCompilerWorkspacePrefix_length o fuel localFrame r hr s.elapsed
  have hentry : localFrame.relocate 206 s.elapsed=s := by
    change {s with pc:=206}=s
    rw [← spost.pc_eq]
  rw [hentry] at hrel
  let result := r.relocate 206 elapsed
  have frame (a : ℕ) (ha : 32 ≤ a) (hlo : a<ws.inputWords) : result.memory a=s.memory a := by
    exact post.memory_eq a (not_mem_gridLaunchScratch a ha) (Or.inl (by omega)) (Or.inl hlo)
  have headers (a : ℕ) (ha : a∈[1,2,3]) : result.memory a=s.memory a := post.headers_eq a ha
  refine ⟨ns+fuel,result,by omega,?_,?_,?_⟩
  · simp only [prescribedCompilerStartPrefix,List.append_assoc] at hs ⊢
    rw [machineSteps_add,hs,Option.bind_some]
    exact hrel
  · refine ⟨?_,post.halted_eq,post.base_eq,(headers 1 (by simp)).trans spost.k_eq,
      (headers 2 (by simp)).trans spost.p_eq,(headers 3 (by simp)).trans spost.f_eq,
      post.parameter_eq,post.scale_eq,post.width_eq,post.wire_eq,post.gate_pointer_eq,
      post.records_eq,post.outputs_eq,?_,?_,post.input_eq.trans spost.input_eq,post.answer_eq.trans spost.answer_eq,
      post.output_eq.trans spost.output_eq,post.query_eq.trans spost.query_eq,post.history_eq.trans spost.history_eq⟩
    · change 206+r.pc=241
      rw [post.pc_eq]
    · intro i
      change result.memory (ws.metadata+i.val)=_
      rw [frame _ (by omega) (by have := i.isLt; omega)]
      exact spost.metadata_eq i
    · intro i
      have hi : 32+i.val<ws.metadata := by
        change 32+i.val<32+Φ.layers.parameterWords.length
        omega
      rw [frame _ (by omega) (by omega)]
      exact spost.parameters_eq i
  · have W := wordLength_pos cap
    have hBC : Φ.B (Φ.chosenPrecision k)+1 ≤ 2*Φ.S (Φ.chosenPrecision k) := by omega
    have bW := Nat.mul_le_mul_right (wordLength cap) hBC
    have fW := Nat.le_mul_of_pos_right fuel W
    have fboundW := Nat.mul_le_mul_right (wordLength cap) fuelBound
    change r.elapsed ≤ 0+4000*(Φ.B (Φ.chosenPrecision k)+1)*wordLength cap at rcost
    change elapsed+0 ≤ s.elapsed+r.elapsed+fuel*(3*wordLength 206) at relcost
    rw [show wordLength 206=8 from rfl] at relcost
    change s.elapsed ≤ 400000*Φ.S (Φ.chosenPrecision k)*wordLength cap at scost
    change elapsed ≤ 500000*Φ.S (Φ.chosenPrecision k)*wordLength cap
    nlinarith only [scost,rcost,relcost,bW,fW,fboundW]

end Autoformalization.ReLUQuadrature
