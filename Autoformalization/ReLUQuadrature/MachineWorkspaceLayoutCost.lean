module

public import Autoformalization.ReLUQuadrature.MachineWorkspaceLayoutFinishMemory

/-! Charged instruction costs of the literal workspace address arithmetic. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem workspaceLayoutAdvanceCost_le (pc cap : ℕ) (s : MachineState)
    (hpc : pc+3≤cap) (h21 : s.memory 21≤cap) (h6 : s.memory 6≤cap) (h19 : s.memory 19≤cap) :
    workspaceLayoutAdvanceCost pc s≤51*wordLength cap := by
  have hW := wordLength_pos cap
  have h0 := wordLength_mono (show pc≤cap by omega)
  have h1 := wordLength_mono (show pc+1≤cap by omega)
  have h2 := wordLength_mono (show pc+2≤cap by omega)
  have h3 := wordLength_mono hpc
  have ha := wordLength_mono h21
  have hb := wordLength_mono h6
  have hc := wordLength_mono h19
  unfold workspaceLayoutAdvanceCost
  omega

theorem workspaceLayoutStoreCost_le (pc cap : ℕ) (s : MachineState)
    (hpc : pc+2≤cap) (h21 : s.memory 21≤cap) (h6 : s.memory 6≤cap) :
    workspaceLayoutStoreCost pc s≤34*wordLength cap := by
  have hW := wordLength_pos cap
  have h0 := wordLength_mono (show pc≤cap by omega)
  have h1 := wordLength_mono (show pc+1≤cap by omega)
  have h2 := wordLength_mono hpc
  have ha := wordLength_mono h21
  have hb := wordLength_mono h6
  unfold workspaceLayoutStoreCost
  omega

theorem workspaceLayoutBefore_cost (s : MachineState) (E w B cap : ℕ)
    (hE : 32≤E) (h31 : s.memory 31=E) (h21 : s.memory 21=E+8)
    (h19 : s.memory 19=w*B) (h20 : s.memory 20=B)
    (hc : E+64+3*(w*B)+B≤cap) :
    (workspaceLayoutBeforeResult s).elapsed≤s.elapsed+400*wordLength cap := by
  have hn (i : ℕ) (hi : i<32) : i≠E+8 ∧ i≠E+9 ∧ i≠E+10 := by omega
  have he : (workspaceLayoutBeforeResult s).elapsed=s.elapsed+298+wordLength E+
      2*wordLength (E+8)+2*wordLength (E+64)+
      2*wordLength (E+9)+2*wordLength (E+64+w*B)+
      2*wordLength (E+10)+2*wordLength (E+64+2*(w*B))+3*wordLength (w*B)+
      wordLength (E+64+3*(w*B))+wordLength B+wordLength (E+64+3*(w*B)+B)+wordLength (E+11) := by
    simp only [workspaceLayoutBeforeResult,workspaceLayoutStrideSetupResult,workspaceLayoutStrideSetupCost,
      workspaceLayoutAdvanceResult,workspaceLayoutAdvanceCost,workspaceLayoutInitResult,MachineState.write,
      Nat.reduceEqDiff,↓reduceIte,h31,h21,h19,h20,Nat.add_assoc,Nat.reduceAdd,
      (hn 19 (by decide)).1,(hn 19 (by decide)).2.1,(hn 20 (by decide)).1,
      (hn 20 (by decide)).2.1,(hn 20 (by decide)).2.2,
      show wordLength 2=2 from rfl,show wordLength 3=2 from rfl,show wordLength 4=3 from rfl,
      show wordLength 5=3 from rfl,show wordLength 6=3 from rfl,show wordLength 7=3 from rfl,
      show wordLength 8=4 from rfl,show wordLength 9=4 from rfl,show wordLength 10=4 from rfl,
      show wordLength 11=4 from rfl,
      show w*B+(w*B)=2*(w*B) by omega,
      show 2*(w*B)+w*B=3*(w*B) by omega]
    clear hn h31 h21 h19 h20 hE hc
    omega
  rw [he]
  have W := wordLength_pos cap
  have W0 := wordLength_mono (show E≤cap by omega)
  have W1 := wordLength_mono (show E+8≤cap by omega)
  have W2 := wordLength_mono (show E+9≤cap by omega)
  have W3 := wordLength_mono (show E+10≤cap by omega)
  have W4 := wordLength_mono (show E+11≤cap by omega)
  have W5 := wordLength_mono (show E+64≤cap by omega)
  have W6 := wordLength_mono (show E+64+w*B≤cap by omega)
  have W7 := wordLength_mono (show E+64+2*(w*B)≤cap by omega)
  have W8 := wordLength_mono (show E+64+3*(w*B)≤cap by omega)
  have W9 := wordLength_mono (show B≤cap by omega)
  have W10 := wordLength_mono hc
  have W11 := wordLength_mono (show w*B≤cap by omega)
  clear he hn h31 h21 h19 h20
  omega

theorem workspaceLayoutFinish_cost (s : MachineState) (H V E p m cap : ℕ)
    (hH : 32≤H) (h5 : s.memory 5=H) (h6 : s.memory 6=V) (h31 : s.memory 31=E)
    (h2 : s.memory 2=p) (h0 : s.memory 0=m)
    (hHC : H+2≤cap) (hVC : V+p+1≤cap) (hEC : E≤cap) (hmC : m≤cap) :
    (workspaceLayoutFinishResult s).elapsed≤s.elapsed+300*wordLength cap := by
  let a := workspaceLayoutCursorResult s
  let b := workspaceLayoutStoreResult 23 a
  let c := workspaceLayoutMagnitudeResult b
  let d := workspaceLayoutGateSetupResult c
  let e := workspaceLayoutStoreResult 28 d
  have hn (i : ℕ) (hi : i<32) : i≠H ∧ i≠H+1 := by omega
  have ha : a.memory 21=H ∧ a.memory 6=V := by
    simp [a,workspaceLayoutCursorResult,MachineState.write,h5,h6]
  have hb : b.memory 6=V ∧ b.memory 2=p ∧ b.memory 21=H+1 ∧ b.memory 31=E ∧ b.memory 0=m := by
    simp [b,a,workspaceLayoutStoreResult,workspaceLayoutCursorResult,MachineState.write,h5,h6,h2,h31,h0,
      (hn 6 (by decide)).1,(hn 2 (by decide)).1,(hn 31 (by decide)).1,(hn 0 (by decide)).1]
  have hc : c.memory 6=V ∧ c.memory 2=p ∧ c.memory 21=H+1 ∧ c.memory 31=E ∧ c.memory 0=m := by
    simp [c,workspaceLayoutMagnitudeResult,MachineState.write,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2]
  have hd : d.memory 6=V+p+1 ∧ d.memory 21=H+1 ∧ d.memory 31=E ∧ d.memory 0=m := by
    simp [d,workspaceLayoutGateSetupResult,MachineState.write,hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2]
  have he : e.memory 6=V+p+1 ∧ e.memory 31=E ∧ e.memory 0=m := by
    simp only [e,workspaceLayoutStoreResult,MachineState.write,Nat.reduceEqDiff,↓reduceIte,
      hd.1,hd.2.1,hd.2.2.1,hd.2.2.2,(hn 6 (by decide)).2,(hn 31 (by decide)).2,(hn 0 (by decide)).2,and_self]
  have ca := workspaceLayoutStoreCost_le 23 cap a (by omega) (by rw [ha.1]; omega) (by rw [ha.2]; omega)
  have cd := workspaceLayoutStoreCost_le 28 cap d (by omega) (by rw [hd.2.1]; omega) (by rw [hd.1]; exact hVC)
  have W := wordLength_pos cap
  have WH := wordLength_mono (show H≤cap by omega)
  have WV := wordLength_mono (show V≤cap by omega)
  have Wp := wordLength_mono (show p≤cap by omega)
  have WVp := wordLength_mono (show V+p≤cap by omega)
  have WVp1 := wordLength_mono hVC
  have WE := wordLength_mono hEC
  have Wm := wordLength_mono hmC
  have cg : workspaceLayoutGateSetupCost c≤47*wordLength cap := by
    simp only [workspaceLayoutGateSetupCost,hc.1,hc.2.1]
    omega
  have ce : workspaceLayoutControlsCost e≤102*wordLength cap := by
    simp only [workspaceLayoutControlsCost,he.1,he.2.1,he.2.2]
    omega
  change e.elapsed+workspaceLayoutControlsCost e≤_
  change c.elapsed+workspaceLayoutGateSetupCost c+workspaceLayoutStoreCost 28 d+
    workspaceLayoutControlsCost e≤_
  change a.elapsed+workspaceLayoutStoreCost 23 a+20+wordLength (b.memory 6)+
    workspaceLayoutGateSetupCost c+workspaceLayoutStoreCost 28 d+workspaceLayoutControlsCost e≤_
  change s.elapsed+20+wordLength (s.memory 5)+workspaceLayoutStoreCost 23 a+20+wordLength (b.memory 6)+
    workspaceLayoutGateSetupCost c+workspaceLayoutStoreCost 28 d+workspaceLayoutControlsCost e≤_
  rw [h5,hb.1]
  generalize workspaceLayoutStoreCost 23 a=costA at ca ⊢
  generalize workspaceLayoutStoreCost 28 d=costD at cd ⊢
  generalize workspaceLayoutGateSetupCost c=costG at cg ⊢
  generalize workspaceLayoutControlsCost e=costE at ce ⊢
  clear a b c d e ha hb hc hd he hn h5 h6 h31 h2 h0
  omega

end Autoformalization.ReLUQuadrature
