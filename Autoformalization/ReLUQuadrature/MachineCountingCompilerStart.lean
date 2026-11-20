module

public import Autoformalization.ReLUQuadrature.CompilerGridPost
public import Autoformalization.ReLUQuadrature.MachineCompilerWorkspace
public import Autoformalization.ReLUQuadrature.MachineCountingGridLaunch

/-! Actual ordinary counting source encoding to first-layer entry, including all grid gate and reference writes. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def countingCompilerStartPrefix : Program := compilerWorkspacePrefix++relocateProgram 153 countingGridLaunchPrefix

theorem countingCompilerStartPrefix_length : countingCompilerStartPrefix.length=188 := by
  simp [countingCompilerStartPrefix,compilerWorkspacePrefix_length,countingGridLaunchPrefix_length]

/-- The complete first-layer frame is produced from encoded input by one uniform program. -/
theorem machineSteps_countingCompilerStart (tail : Program) (o : Oracle) (Φ : Network) (m k : ℕ) (hk : k ≤ m) :
    ∃ steps result, steps ≤ 300*Φ.S m ∧
      machineSteps (countingCompilerStartPrefix++tail) o steps (initialState (problemEncoding Φ m k))=some result ∧
      CompilerGridPost Φ m k (m+k) 188 result ∧
      result.elapsed ≤ 200000*Φ.S m*wordLength (1024*Φ.S m) := by
  obtain ⟨ns,s,hns,hs,spost,scost⟩ :=
    machineSteps_compilerWorkspace (relocateProgram 153 countingGridLaunchPrefix++tail) o Φ m k hk
  let ws := Φ.compilerWorkspace m
  let cap := 1024*Φ.S m
  have hS := Φ.S_pos m
  have hB := Φ.B_le_S m
  have hm := Φ.m_le_S m
  have hmb : m ≤ Φ.B m := by have h := Φ.input_width_le_B m; omega
  have hG := Φ.compilerWorkspace_gates_le m
  have hE : 32 ≤ ws.metadata := by dsimp [ws,Network.compilerWorkspace,compilerWorkspace]; omega
  have hEI : ws.metadata+64=ws.inputWords := by rfl
  have hIG : ws.inputWords+Φ.B m ≤ ws.gates := by
    dsimp [ws,Network.compilerWorkspace,compilerWorkspace]
    omega
  have hGC : ws.gates+3 ≤ cap := by change ws.gates ≤ 117*Φ.S m at hG; dsimp [cap]; omega
  have hEC : ws.metadata ≤ cap := by omega
  have hNC : m+k+1 ≤ cap := by dsimp [cap]; omega
  let localFrame := {s with pc:=0,elapsed:=0}
  obtain ⟨r,hr,post,rcost⟩ := machineSteps_countingGridLaunch [] o localFrame m k (Φ.B m)
    ws.inputWords ws.gates ws.metadata cap rfl spost.halted_eq spost.m_eq spost.k_eq spost.width_eq
    spost.input_pointer_eq spost.gate_pointer_eq spost.metadata_base_eq hk hmb (by omega) (by omega) hIG hGC hNC hEC
  simp only [List.append_nil] at hr
  let fuel := 5*(Φ.B m-m)+6*m+26
  have fuelBound : fuel ≤ 37*Φ.S m := by dsimp [fuel]; omega
  obtain ⟨elapsed,hrel,relcost⟩ := machineSteps_relocate compilerWorkspacePrefix countingGridLaunchPrefix tail 153
    compilerWorkspacePrefix_length o fuel localFrame r hr s.elapsed
  have hentry : localFrame.relocate 153 s.elapsed=s := by
    change {s with pc:=153}=s
    rw [← spost.pc_eq]
  rw [hentry] at hrel
  let result := r.relocate 153 elapsed
  have frame (a : ℕ) (ha : 32 ≤ a) (hlo : a<ws.inputWords) : result.memory a=s.memory a := by
    exact post.memory_eq a (not_mem_gridLaunchScratch a ha) (Or.inl (by omega)) (Or.inl hlo)
  have headers (a : ℕ) (ha : a∈[1,2,3]) : result.memory a=s.memory a := post.headers_eq a ha
  refine ⟨ns+fuel,result,by omega,?_,?_,?_⟩
  · simp only [countingCompilerStartPrefix,List.append_assoc] at hs ⊢
    rw [machineSteps_add,hs,Option.bind_some]
    exact hrel
  · refine ⟨?_,post.halted_eq,post.base_eq,(headers 1 (by simp)).trans spost.k_eq,
      (headers 2 (by simp)).trans spost.p_eq,(headers 3 (by simp)).trans spost.f_eq,
      post.parameter_eq,post.scale_eq,post.width_eq,post.wire_eq,post.gate_pointer_eq,
      post.records_eq,post.outputs_eq,?_,?_,post.input_eq.trans spost.input_eq,post.answer_eq.trans spost.answer_eq,
      post.output_eq.trans spost.output_eq,post.query_eq.trans spost.query_eq,post.history_eq.trans spost.history_eq⟩
    · change 153+r.pc=188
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
    have hBC : Φ.B m+1 ≤ 2*Φ.S m := by omega
    have bW := Nat.mul_le_mul_right (wordLength cap) hBC
    have fW := Nat.le_mul_of_pos_right fuel W
    have fboundW := Nat.mul_le_mul_right (wordLength cap) fuelBound
    change r.elapsed ≤ 0+4000*(Φ.B m+1)*wordLength cap at rcost
    change elapsed+0 ≤ s.elapsed+r.elapsed+fuel*(3*wordLength 153) at relcost
    rw [show wordLength 153=8 from rfl] at relcost
    change s.elapsed ≤ 100000*Φ.S m*wordLength cap at scost
    change elapsed ≤ 200000*Φ.S m*wordLength cap
    nlinarith only [scost,rcost,relcost,bW,fW,fboundW]

end Autoformalization.ReLUQuadrature
