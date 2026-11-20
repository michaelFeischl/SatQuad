module

public import Autoformalization.ReLUQuadrature.MachineGridLaunchSource

/-! Real reservation of the extra threshold primary inputs before grid and network generation. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def countingGridLaunchPrefix : Program := [.add 8 0 1]++relocateProgram 1 gridLaunchPrefix

theorem countingGridLaunchPrefix_length : countingGridLaunchPrefix.length=35 := by
  simp [countingGridLaunchPrefix,gridLaunchPrefix_length]

def countingGridLaunchHeaderResult (s : MachineState) : MachineState :=
  {s.write 8 (s.memory 0+s.memory 1) with
    pc:=1,elapsed:=s.elapsed+10+wordLength (s.memory 0)+wordLength (s.memory 1)}

theorem machineSteps_countingGridLaunch_header (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (countingGridLaunchPrefix++tail) o 1 s=some (countingGridLaunchHeaderResult s) := by
  simp [countingGridLaunchPrefix,countingGridLaunchHeaderResult,machineSteps,machineStep,hp,hh,
    MachineState.write,instructionCost,Instruction.immediates,wordLength]
  omega

/-- Both groups of primary wires are counted by an actual addition before any gate is emitted. -/
theorem machineSteps_countingGridLaunch (tail : Program) (o : Oracle) (s : MachineState)
    (m k B O G E cap : ℕ) (hp : s.pc=0) (hh : s.halted=false)
    (h0 : s.memory 0=m) (h1 : s.memory 1=k) (h20 : s.memory 20=B)
    (h5 : s.memory 5=O) (h12 : s.memory 12=G) (h31 : s.memory 31=E)
    (hkm : k ≤ m) (hmb : m ≤ B) (hO : 32 ≤ O) (hG : 32 ≤ G) (hOG : O+B ≤ G)
    (hGC : G+3 ≤ cap) (hNC : m+k+1 ≤ cap) (hEC : E ≤ cap) :
    ∃ result, machineSteps (countingGridLaunchPrefix++tail) o (5*(B-m)+6*m+26) s=some result ∧
      GridLaunchPost s result 35 m B (m+k) O G E ∧
      result.elapsed ≤ s.elapsed+4000*(B+1)*wordLength cap := by
  let prepared := countingGridLaunchHeaderResult s
  have pm (a : ℕ) (ha : a≠8) : prepared.memory a=s.memory a := by
    simp [prepared,countingGridLaunchHeaderResult,MachineState.write,ha]
  let localFrame := {prepared with pc:=0,elapsed:=0}
  have p8 : localFrame.memory 8=m+k := by
    simp [localFrame,prepared,countingGridLaunchHeaderResult,MachineState.write,h0,h1]
  obtain ⟨r,hr,post,hcost⟩ := machineSteps_gridLaunch [] o localFrame m B (m+k) O G E cap rfl hh
    ((pm 0 (by decide)).trans h0) ((pm 20 (by decide)).trans h20) p8
    ((pm 5 (by decide)).trans h5) ((pm 12 (by decide)).trans h12) ((pm 31 (by decide)).trans h31)
    hmb hO hG hOG hGC hNC hEC
  simp only [List.append_nil] at hr
  obtain ⟨elapsed,hrel,relcost⟩ := machineSteps_relocate [.add 8 0 1] gridLaunchPrefix tail 1 rfl o
    (5*(B-m)+6*m+25) localFrame r hr prepared.elapsed
  have hentry : localFrame.relocate 1 prepared.elapsed=prepared := rfl
  rw [hentry] at hrel
  let result := r.relocate 1 elapsed
  refine ⟨result,?_,?_,?_⟩
  · rw [show 5*(B-m)+6*m+26=1+(5*(B-m)+6*m+25) by omega,machineSteps_add,
      machineSteps_countingGridLaunch_header tail o s hp hh,Option.bind_some]
    exact hrel
  · refine ⟨?_,post.halted_eq,post.base_eq,post.parameter_eq,post.scale_eq,post.width_eq,
      post.wire_eq,post.gate_pointer_eq,post.records_eq,post.outputs_eq,?_,post.input_eq,
      post.answer_eq,post.output_eq,post.query_eq,post.history_eq,?_⟩
    · change 1+r.pc=35
      rw [post.pc_eq]
    · intro a ha
      change r.memory a=s.memory a
      rw [post.headers_eq a ha]
      apply pm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      omega
    · intro a ha hgate hout
      change r.memory a=s.memory a
      rw [post.memory_eq a ha hgate hout]
      apply pm
      intro he
      subst a
      exact ha (by simp [gridLaunchScratch,gridInputExtensionScratch])
  · have W := wordLength_pos cap
    have wm := wordLength_mono (show m ≤ cap by omega)
    have wk := wordLength_mono (show k ≤ cap by omega)
    have bW := Nat.le_mul_of_pos_right B W
    have delta : B-m ≤ B := Nat.sub_le _ _
    change r.elapsed ≤ 0+3000*(B+1)*wordLength cap at hcost
    change elapsed+0 ≤ prepared.elapsed+r.elapsed+(5*(B-m)+6*m+25)*(3*wordLength 1) at relcost
    simp only [prepared,countingGridLaunchHeaderResult,h0,h1,show wordLength 1=1 from rfl] at relcost
    change elapsed ≤ _
    nlinarith only [hcost,relcost,W,wm,wk,bW,delta,hmb]

end Autoformalization.ReLUQuadrature
