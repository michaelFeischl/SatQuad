module

public import Autoformalization.ReLUQuadrature.MachineGridLaunchSteps

/-! Complete actual grid-input generation and canonical first-layer entry controls. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

structure GridLaunchPost (before after : MachineState) (pc m B N O G E : ℕ) : Prop where
  pc_eq : after.pc=pc
  halted_eq : after.halted=false
  base_eq : after.memory 0=E
  parameter_eq : after.memory 15=32
  scale_eq : after.memory 17=m
  width_eq : after.memory 20=B
  wire_eq : after.memory 8=N+1
  gate_pointer_eq : after.memory 12=G+3
  records_eq : ∀ i : Fin 3, after.memory (G+i.val)=0
  outputs_eq : ∀ i : Fin B, after.memory (O+i.val)=if i.val<B-m then N else i.val-(B-m)
  headers_eq : ∀ a, a∈[1,2,3] → after.memory a=before.memory a
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ a, a∉gridLaunchScratch → (a<G ∨ G+3 ≤ a) → (a<O ∨ O+B ≤ a) → after.memory a=before.memory a

/-- No grid reference table or first-layer port is assumed: every value is emitted by the actual program. -/
theorem machineSteps_gridLaunch (tail : Program) (o : Oracle) (s : MachineState)
    (m B N O G E cap : ℕ) (hp : s.pc=0) (hh : s.halted=false)
    (h0 : s.memory 0=m) (h20 : s.memory 20=B) (h8 : s.memory 8=N)
    (h5 : s.memory 5=O) (h12 : s.memory 12=G) (h31 : s.memory 31=E)
    (hmb : m ≤ B) (hO : 32 ≤ O) (hG : 32 ≤ G) (hOG : O+B ≤ G)
    (hGC : G+3 ≤ cap) (hNC : N+1 ≤ cap) (hEC : E ≤ cap) :
    ∃ result, machineSteps (gridLaunchPrefix++tail) o (5*(B-m)+6*m+25) s=some result ∧
      GridLaunchPost s result 34 m B N O G E ∧
      result.elapsed ≤ s.elapsed+3000*(B+1)*wordLength cap := by
  obtain ⟨g,hg,post,hcost⟩ := machineSteps_gridInputExtension (gridLaunchFinish++tail) o
    m B N O G cap hmb s hp hh h0 h20 h8 h5 h12 hO hG hOG hGC hNC
  have gm (a : ℕ) (ha : a∉gridInputExtensionScratch) (hlo : a<32) : g.memory a=s.memory a :=
    post.memory_eq a ha (Or.inl (by omega)) (Or.inl (by omega))
  have g0 : g.memory 0=m := (gm 0 (by decide) (by decide)).trans h0
  have g31 : g.memory 31=E := (gm 31 (by decide) (by decide)).trans h31
  have g20 : g.memory 20=B := (gm 20 (by decide) (by decide)).trans h20
  let result := gridLaunchFinishResult g
  have rm (a : ℕ) (h0 : a≠0) (h15 : a≠15) (h17 : a≠17) : result.memory a=g.memory a := by
    simp [result,gridLaunchFinishResult,MachineState.write,h0,h15,h17]
  refine ⟨result,?_,?_,?_⟩
  · rw [show 5*(B-m)+6*m+25=(5*(B-m)+6*m+22)+3 by omega]
    simp only [gridLaunchPrefix,List.append_assoc] at hg ⊢
    rw [machineSteps_add,hg,Option.bind_some]
    exact machineSteps_gridLaunch_finish tail o g post.pc_eq post.halted_eq
  · refine ⟨rfl,post.halted_eq,?_,rfl,?_,?_,?_,?_,?_,?_,?_,post.input_eq,post.answer_eq,
      post.output_eq,post.query_eq,post.history_eq,?_⟩
    · simp [result,gridLaunchFinishResult,MachineState.write,g31]
    · simp [result,gridLaunchFinishResult,MachineState.write,g0]
    · exact (rm 20 (by decide) (by decide) (by decide)).trans g20
    · exact (rm 8 (by decide) (by decide) (by decide)).trans post.wire_eq
    · exact (rm 12 (by decide) (by decide) (by decide)).trans post.pointer_eq
    · intro i
      exact (rm _ (by omega) (by omega) (by omega)).trans (post.records_eq i)
    · intro i
      exact (rm _ (by omega) (by omega) (by omega)).trans (post.outputs_eq i)
    · intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl
      all_goals exact (rm _ (by decide) (by decide) (by decide)).trans (gm _ (by decide) (by decide))
    · intro a ha hgate hout
      have h4 : a∉gridInputExtensionScratch ∧ a≠0 ∧ a≠15 ∧ a≠17 := by
        clear * - ha
        simp only [gridLaunchScratch,gridInputExtensionScratch,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at ha ⊢
        tauto
      exact (rm a h4.2.1 h4.2.2.1 h4.2.2.2).trans (post.memory_eq a h4.1 hgate hout)
  · have W := wordLength_pos cap
    have wm := wordLength_mono (show m ≤ cap by omega)
    have wE := wordLength_mono hEC
    change g.elapsed+68+wordLength (g.memory 0)+wordLength (g.memory 31) ≤ _
    rw [g0,g31]
    nlinarith only [hcost,W,wm,wE,Nat.zero_le (B*wordLength cap)]

end Autoformalization.ReLUQuadrature
