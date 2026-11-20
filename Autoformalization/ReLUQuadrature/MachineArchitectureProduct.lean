module

public import Autoformalization.ReLUQuadrature.MachineArchitectureProductSteps
public import Autoformalization.ReLUQuadrature.MachineArchitectureRecords

/-! Actual iteration and complete scan of the parsed source architecture. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- The scan touches named control cells only; all buffers and all heap cells are retained. -/
structure ArchitectureFrame (before after : MachineState) : Prop where
  halted_eq : after.halted=before.halted
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, 5 ≤ i → i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 10 → i ≠ 15 → i ≠ 21 →
    after.memory i=before.memory i

theorem ArchitectureFrame.trans {a b c : MachineState} (h : ArchitectureFrame a b)
    (k : ArchitectureFrame b c) : ArchitectureFrame a c := by
  refine ⟨k.halted_eq.trans h.halted_eq,k.input_eq.trans h.input_eq,k.answer_eq.trans h.answer_eq,
    k.output_eq.trans h.output_eq,k.query_eq.trans h.query_eq,k.history_eq.trans h.history_eq,?_⟩
  intro i hi h5 h6 h7 h10 h15 h21
  exact (k.memory_eq i hi h5 h6 h7 h10 h15 h21).trans (h.memory_eq i hi h5 h6 h7 h10 h15 h21)

/-- A transparent bound recording both real multiplication calls and the fixed surrounding instructions. -/
def architectureIterationBudget (base n w a : ℕ) : ℕ :=
  (150+2*wordLength base+2*wordLength (base+1)+wordLength (base+2)+wordLength n+2*wordLength w+wordLength a)+
  250*((w+1).bits.length+1)*(wordLength a+wordLength (w+1)+2)+(7*(w+1).bits.length+3)*12+
  (57+wordLength (a*(w+1))+wordLength w+wordLength n)+
  250*((n+1).bits.length+1)*(wordLength w+wordLength (n+1)+2)+(7*(n+1).bits.length+3)*15+
  (104+wordLength (w*(n+1))+wordLength base+wordLength (2*(w*(n+1)))+wordLength (base+2*(w*(n+1))))

/-- A hidden record is scanned using its actual widths loaded from RAM. -/
theorem machineSteps_architecture_iteration (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=6) (hh : s.halted=false) (hone : s.memory 22=1)
    (hbase : 32 ≤ s.memory 5) (htag : s.memory (s.memory 5)=1) :
    ∃ steps result,
      steps ≤ 22+7*(s.memory (s.memory 5+2)+1).bits.length+7*(s.memory (s.memory 5+1)+1).bits.length ∧
      machineSteps (architectureProductPrefix++tail) o steps s=some result ∧
      result.pc=6 ∧ ArchitectureFrame s result ∧
      result.memory 5=s.memory 5+2*(s.memory (s.memory 5+2)*(s.memory (s.memory 5+1)+1))+3 ∧
      result.memory 21=s.memory 21*(s.memory (s.memory 5+2)+1) ∧
      result.elapsed ≤ s.elapsed+architectureIterationBudget (s.memory 5)
        (s.memory (s.memory 5+1)) (s.memory (s.memory 5+2)) (s.memory 21) := by
  let prepared := architecturePrepareResult s
  let pre1 := architectureProductInit++architectureProductPrepare
  let post1 := architectureProductBridge++relocateProgram 26 productPrefix++
    architectureProductFooter++architectureProductRestore++tail
  have hp1 : pre1.length=14 := rfl
  obtain ⟨n1,r1,hs1,hr1,hpR1,hhR1,hm1,hi1,ha1,ho1,hq1,hist1,hmem1,hcost1⟩ :=
    machineSteps_architecture_product_block pre1 post1 14 hp1 o prepared rfl hh
  have hprep : machineSteps (architectureProductPrefix++tail) o 8 s=some prepared := by
    simpa only [post1,architectureProductPrefix,List.append_assoc] using
      machineSteps_architecture_prepare (relocateProgram 14 productPrefix++post1) o s hp hh hone hbase htag
  have hrun1 : machineSteps (architectureProductPrefix++tail) o n1 prepared=some r1 := by
    simpa only [pre1,post1,architectureProductPrefix,List.append_assoc] using hr1
  have hcontrols (i : ℕ) (hi : 5 ≤ i) : r1.memory i=prepared.memory i := hmem1 i hi
  have hRone : r1.memory 22=1 := by
    rw [hcontrols 22 (by omega)]
    simpa [prepared,architecturePrepareResult,MachineState.write] using hone
  let bridged := architectureBridgeResult r1
  let pre2 := pre1++relocateProgram 14 productPrefix++architectureProductBridge
  have hp2 : pre2.length=26 := by
    simp [pre2,hp1,productPrefix_length,architectureProductBridge]
  have hbridge : machineSteps (architectureProductPrefix++tail) o 3 r1=some bridged := by
    have hlen : (pre1++relocateProgram 14 productPrefix).length=23 := by simp [hp1,productPrefix_length]
    have h := machineSteps_architecture_bridge (pre1++relocateProgram 14 productPrefix)
      (relocateProgram 26 productPrefix++architectureProductFooter++architectureProductRestore++tail)
      hlen o r1 hpR1 hhR1 hRone
    simpa only [pre1,architectureProductPrefix,List.append_assoc] using h
  obtain ⟨n2,r2,hs2,hr2,hpR2,hhR2,hm2,hi2,ha2,ho2,hq2,hist2,hmem2,hcost2⟩ :=
    machineSteps_architecture_product_block pre2 (architectureProductFooter++architectureProductRestore++tail)
      26 hp2 o bridged rfl hhR1
  have hrun2 : machineSteps (architectureProductPrefix++tail) o n2 bridged=some r2 := by
    simpa only [pre2,pre1,architectureProductPrefix,List.append_assoc] using hr2
  have hfooter : machineSteps (architectureProductPrefix++tail) o 5 r2=some (architectureFooterResult r2) := by
    have hlen : (pre2++relocateProgram 26 productPrefix).length=35 := by simp [hp2,productPrefix_length]
    have h := machineSteps_architecture_footer (pre2++relocateProgram 26 productPrefix)
      (architectureProductRestore++tail) hlen o r2 hpR2 hhR2
    simpa only [pre2,pre1,architectureProductPrefix,List.append_assoc] using h
  have hmR1 : r1.memory 2=s.memory 21*(s.memory (s.memory 5+2)+1) := by
    simpa [prepared,architecturePrepareResult,MachineState.write] using hm1
  have hmR2 : r2.memory 2=s.memory (s.memory 5+2)*(s.memory (s.memory 5+1)+1) := by
    simpa [bridged,architectureBridgeResult,MachineState.write,hcontrols,
      prepared,architecturePrepareResult] using hm2
  have hmemR2 (i : ℕ) (hi : 5 ≤ i) (h21 : i ≠ 21) : r2.memory i=prepared.memory i := by
    rw [hmem2 i hi]
    simp only [bridged,architectureBridgeResult,MachineState.write,
      show i ≠ 0 by omega,show i ≠ 1 by omega,h21,↓reduceIte]
    exact hcontrols i hi
  have hptr : r2.memory 5=s.memory 5 := by
    simpa [prepared,architecturePrepareResult,MachineState.write] using hmemR2 5 (by omega) (by omega)
  have hacc : r2.memory 21=s.memory 21*(s.memory (s.memory 5+2)+1) := by
    rw [hmem2 21 (by omega)]
    simp [bridged,architectureBridgeResult,MachineState.write,hmR1]
  refine ⟨8+n1+3+n2+5,architectureFooterResult r2,?_,?_,rfl,?_,?_,?_,?_⟩
  · simp [prepared,architecturePrepareResult,bridged,architectureBridgeResult,
      MachineState.write,↓reduceIte] at hs1 hs2
    rw [hcontrols 6 (by omega)] at hs2
    simp [prepared,architecturePrepareResult,MachineState.write] at hs2
    omega
  · rw [machineSteps_add,machineSteps_add,machineSteps_add,machineSteps_add,hprep,
      Option.bind_some,hrun1,Option.bind_some,hbridge,Option.bind_some,hrun2,Option.bind_some]
    exact hfooter
  · refine ⟨hhR2.trans hh.symm,hi2.trans hi1,ha2.trans ha1,ho2.trans ho1,hq2.trans hq1,hist2.trans hist1,?_⟩
    intro i hi h5 h6 h7 h10 h15 h21
    simp only [architectureFooterResult,MachineState.write,h5,h15,show i ≠ 2 by omega,↓reduceIte]
    rw [hmemR2 i hi h21]
    simp [prepared,architecturePrepareResult,MachineState.write,h6,h7,h10,h15,
      show i ≠ 0 by omega,show i ≠ 1 by omega]
  · simp [architectureFooterResult,MachineState.write,hptr,hmR2]
  · simp [architectureFooterResult,MachineState.write,hacc]
  · have hs1' : n1 ≤ 7*(s.memory (s.memory 5+2)+1).bits.length+3 := by
      simpa [prepared,architecturePrepareResult,MachineState.write] using hs1
    have hs2' : n2 ≤ 7*(s.memory (s.memory 5+1)+1).bits.length+3 := by
      simpa [bridged,architectureBridgeResult,MachineState.write,hcontrols,prepared,architecturePrepareResult] using hs2
    have hc1 := hcost1
    have hc2 := hcost2
    simp [prepared,architecturePrepareResult,MachineState.write,
      show wordLength 14=4 from rfl] at hc1
    simp [bridged,architectureBridgeResult,MachineState.write,hcontrols,
      prepared,architecturePrepareResult,show wordLength 26=5 from rfl] at hc2
    have hbridgecost : architectureBridgeCost r1=57+wordLength (s.memory 21*(s.memory (s.memory 5+2)+1))+
        wordLength (s.memory (s.memory 5+2))+wordLength (s.memory (s.memory 5+1)) := by
      simp [architectureBridgeCost,hmR1,hcontrols,prepared,architecturePrepareResult,MachineState.write]
    change r2.elapsed+architectureFooterCost r2 ≤ _
    unfold architectureIterationBudget architecturePrepareCost at *
    rw [hbridgecost] at hc2
    simp only [architectureFooterCost,hptr,hmR2]
    omega

namespace Layers

/-- Fixed instruction-count allowance for the two binary multiplication loops per hidden record. -/
def architectureFuel {p n : ℕ+} : Layers p n → ℕ
  | .output _ => 0
  | .hidden w (_ : Layer _ n _) tail =>
      22+7*((w : ℕ)+1).bits.length+7*((n : ℕ)+1).bits.length+tail.architectureFuel

/-- Literal scan budget; the multiplicand grows, but each multiplier is a source width plus one. -/
def architectureCost {p n : ℕ+} : Layers p n → ℕ → ℕ → ℕ
  | .output _, _, _ => 0
  | .hidden w (A : Layer _ n _) tail, base, a =>
      architectureIterationBudget base n w a+
        tail.architectureCost (base+(1::A.parameterWords).length) (a*((w : ℕ)+1))

end Layers

/-- Scan all hidden records; the final zero tag is read by the separate real exit block. -/
theorem machineSteps_architecture_scan {p n : ℕ+} (N : Layers p n) (programTail : Program)
    (o : Oracle) (s : MachineState) (base : ℕ)
    (hp : s.pc=6) (hh : s.halted=false) (hone : s.memory 22=1)
    (hbase : 32 ≤ base) (hptr : s.memory 5=base)
    (hram : ∀ i : Fin N.parameterWords.length, s.memory (base+i.val)=N.parameterWords[i.val]) :
    ∃ steps result, steps ≤ N.architectureFuel ∧
      machineSteps (architectureProductPrefix++programTail) o steps s=some result ∧
      result.pc=6 ∧ ArchitectureFrame s result ∧
      result.memory 5=base+N.architecturePrefixLength ∧
      result.memory 21=s.memory 21*N.R ∧ result.memory (result.memory 5)=0 ∧
      result.elapsed ≤ s.elapsed+N.architectureCost base (s.memory 21) := by
  induction N generalizing s base with
  | output A =>
    refine ⟨0,s,by rfl,rfl,hp,?_,?_,?_,?_,by rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by intros; rfl⟩
    · simpa only [Layers.architecturePrefixLength,Nat.add_zero] using hptr
    · simp only [Layers.R,Nat.mul_one]
    · rw [hptr]
      exact Layers.architecture_ram_output A s.memory base hram
  | @hidden n w A next ih =>
    obtain ⟨htag,hn,hw,htail⟩ := Layers.architecture_ram_hidden A next s.memory base hram
    obtain ⟨first,mid,hfuel,hrun,hpc,hframe,hnext,hR,htime⟩ :=
      machineSteps_architecture_iteration programTail o s hp hh hone (by omega) (by simpa [hptr] using htag)
    simp only [hptr,hn,hw] at hfuel hnext hR htime
    have hnextptr : mid.memory 5=base+(1::A.parameterWords).length := by
      rw [hnext,A.tagged_parameterWords_length]
      ring
    have hnextbase : 32 ≤ base+(1::A.parameterWords).length := by omega
    have hnextone : mid.memory 22=1 := by
      rw [hframe.memory_eq 22 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hone
    have hnextRAM : ∀ i : Fin next.parameterWords.length,
        mid.memory (base+(1::A.parameterWords).length+i.val)=next.parameterWords[i.val] := by
      intro i
      rw [hframe.memory_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact htail i
    obtain ⟨rest,result,hrestFuel,hrest,hresultPc,hresultFrame,hresultPtr,hresultR,hzero,hcost⟩ :=
      ih mid (base+(1::A.parameterWords).length) hpc (hframe.halted_eq.trans hh)
        hnextone hnextbase hnextptr hnextRAM
    refine ⟨first+rest,result,?_,?_,hresultPc,hframe.trans hresultFrame,?_,?_,hzero,?_⟩
    · change first+rest ≤ 22+7*((w : ℕ)+1).bits.length+7*((n : ℕ)+1).bits.length+next.architectureFuel
      omega
    · rw [machineSteps_add,hrun,Option.bind_some]
      exact hrest
    · simpa only [Layers.architecturePrefixLength,Nat.add_assoc] using hresultPtr
    · rw [hresultR,hR]
      simp only [Layers.R,Nat.mul_assoc]
    · rw [hR] at hcost
      change result.elapsed ≤ s.elapsed+(architectureIterationBudget base n w (s.memory 21)+_)
      omega

/-- Address bounds and the true final product bound the executed arithmetic, without bounding R by S. -/
theorem architectureIterationBudget_le (base n w a cap Rcap : ℕ)
    (hrecord : base+3+2*(w*(n+1)) ≤ cap) (hn : n+1 ≤ cap) (hw : w+1 ≤ cap)
    (ha : a ≤ Rcap) (hap : a*(w+1) ≤ Rcap) :
    architectureIterationBudget base n w a ≤
      10000*(wordLength cap+1)*(wordLength cap+wordLength Rcap+1) := by
  have hbase := wordLength_mono (show base ≤ cap by omega)
  have hbase1 := wordLength_mono (show base+1 ≤ cap by omega)
  have hbase2 := wordLength_mono (show base+2 ≤ cap by omega)
  have hn0 := wordLength_mono (show n ≤ cap by omega)
  have hw0 := wordLength_mono (show w ≤ cap by omega)
  have hn1 := wordLength_mono hn
  have hw1 := wordLength_mono hw
  have hwa := wordLength_mono ha
  have hwap := wordLength_mono hap
  have hprod := wordLength_mono (show w*(n+1) ≤ cap by omega)
  have hprod2 := wordLength_mono (show 2*(w*(n+1)) ≤ cap by omega)
  have haddr := wordLength_mono (show base+2*(w*(n+1)) ≤ cap by omega)
  have hbn := bits_length_le_wordLength_of_le hn
  have hbw := bits_length_le_wordLength_of_le hw
  have hfirst := Nat.mul_le_mul (Nat.mul_le_mul_left 250 (Nat.add_le_add_right hbw 1))
    (show wordLength a+wordLength (w+1)+2 ≤ wordLength Rcap+wordLength cap+2 by omega)
  have hsecond := Nat.mul_le_mul (Nat.mul_le_mul_left 250 (Nat.add_le_add_right hbn 1))
    (show wordLength w+wordLength (n+1)+2 ≤ 2*wordLength cap+2 by omega)
  calc
    architectureIterationBudget base n w a ≤
        311+14*wordLength cap+2*wordLength Rcap+
          250*(wordLength cap+1)*(wordLength Rcap+wordLength cap+2)+
          250*(wordLength cap+1)*(2*wordLength cap+2)+27*(7*wordLength cap+3) := by
      unfold architectureIterationBudget
      omega
    _ ≤ _ := by
      have hK := wordLength_pos cap
      have hT := wordLength_pos Rcap
      nlinarith only [hK,hT]

namespace Layers

theorem architectureFuel_le {p n : ℕ+} (N : Layers p n) (cap : ℕ)
    (hW : N.maxWidth+1 ≤ cap) :
    N.architectureFuel ≤ (22+14*wordLength cap)*(N.depth-1) := by
  induction N with
  | output A => simp only [architectureFuel,depth,Nat.sub_self,Nat.mul_zero,le_refl]
  | @hidden n w A next ih =>
    have hn := (Layers.hidden w A next).inputWidth_le_maxWidth
    have hw := hiddenWidth_le_maxWidth w A next
    have ht := tail_maxWidth_le w A next
    have hbn := bits_length_le_wordLength_of_le (show (n : ℕ)+1 ≤ cap by omega)
    have hbw := bits_length_le_wordLength_of_le (show (w : ℕ)+1 ≤ cap by omega)
    have hi := ih (by omega)
    have hd := next.depth_pos
    simp only [architectureFuel,depth,Nat.add_sub_cancel]
    have he : (22+14*wordLength cap)*next.depth=
        (22+14*wordLength cap)*(next.depth-1)+(22+14*wordLength cap) := by
      have he : next.depth=next.depth-1+1 := by omega
      conv_lhs => rw [he]
      ring
    rw [he]
    omega

theorem architectureCost_le {p n : ℕ+} (N : Layers p n) (base a cap : ℕ)
    (hrecord : base+N.parameterWords.length ≤ cap) (hW : N.maxWidth+1 ≤ cap) :
    N.architectureCost base a ≤
      10000*(N.depth-1)*(wordLength cap+1)*(wordLength cap+wordLength (a*N.R)+1) := by
  induction N generalizing base a with
  | output A => simp only [architectureCost,depth,Nat.sub_self,Nat.mul_zero,Nat.zero_mul,le_refl]
  | @hidden n w A next ih =>
    have he : (Layers.hidden w A next).parameterWords.length=
        (1::A.parameterWords).length+next.parameterWords.length := by
      simp only [parameterWords,List.length_cons,List.length_append]
      omega
    have hfront : (1::A.parameterWords).length=3+2*((w : ℕ)*((n : ℕ)+1)) := by
      rw [A.tagged_parameterWords_length]
      ring
    have hn := (Layers.hidden w A next).inputWidth_le_maxWidth
    have hw := hiddenWidth_le_maxWidth w A next
    have ht := tail_maxWidth_le w A next
    have hrec : base+3+2*((w : ℕ)*((n : ℕ)+1)) ≤ cap := by rw [he,hfront] at hrecord; omega
    have hncap : (n : ℕ)+1 ≤ cap := by omega
    have hwcap : (w : ℕ)+1 ≤ cap := by omega
    have ha : a ≤ a*(Layers.hidden w A next).R := Nat.le_mul_of_pos_right a (R_pos _)
    have hap : a*((w : ℕ)+1) ≤ a*(Layers.hidden w A next).R := by
      simpa only [R,Nat.mul_assoc] using Nat.le_mul_of_pos_right (a*((w : ℕ)+1)) next.R_pos
    have hfirst := architectureIterationBudget_le base n w a cap (a*(Layers.hidden w A next).R)
      hrec hncap hwcap ha hap
    have htailRec : base+(1::A.parameterWords).length+next.parameterWords.length ≤ cap := by
      rw [he] at hrecord
      omega
    have htail := ih (base+(1::A.parameterWords).length) (a*((w : ℕ)+1)) htailRec (by omega)
    have hd := next.depth_pos
    simp only [R,Nat.mul_assoc] at hfirst htail ⊢
    change architectureIterationBudget base n w a+next.architectureCost _ _ ≤ _
    simp only [depth,Nat.add_sub_cancel]
    have heDepth : next.depth=1+(next.depth-1) := by omega
    conv_rhs => rw [heDepth]
    nlinarith only [hfirst,htail]

end Layers
/-- Full caller-visible state after the executable save, scan, and restore program. -/
structure ArchitectureProductPost (before after : MachineState) {p n : ℕ+} (N : Layers p n) : Prop where
  pc_eq : after.pc=44
  halted_eq : after.halted=false
  headers_eq : ∀ i : Fin 4, after.memory i.val=before.memory i.val
  product_eq : after.memory 21=N.R
  pointer_eq : after.memory 5=before.memory 5+N.architecturePrefixLength
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, 5 ≤ i → i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 10 → i ≠ 15 → i ≠ 21 →
    i ≠ 22 → i ≠ 23 → i ≠ 24 → i ≠ 25 → i ≠ 26 → after.memory i=before.memory i

/-- The fixed 44-instruction program computes the actual hidden-width product from canonical RAM.
The cap is an allocation/address bound; R is charged at its own actual binary length. -/
theorem machineSteps_architecture_product {p n : ℕ+} (N : Layers p n) (tail : Program)
    (o : Oracle) (s : MachineState) (cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (hbase : 32 ≤ s.memory 5)
    (hrecord : s.memory 5+N.parameterWords.length ≤ cap) (hW : N.maxWidth+1 ≤ cap)
    (hram : ∀ i : Fin N.parameterWords.length,
      s.memory (s.memory 5+i.val)=N.parameterWords[i.val]) :
    ∃ steps result,
      steps ≤ 12+(22+14*wordLength cap)*(N.depth-1) ∧
      machineSteps (architectureProductPrefix++tail) o steps s=some result ∧
      ArchitectureProductPost s result N ∧
      result.elapsed ≤ s.elapsed+193+wordLength cap+
        2*(wordLength (s.memory 0)+wordLength (s.memory 1)+wordLength (s.memory 2)+wordLength (s.memory 3))+
        10000*(N.depth-1)*(wordLength cap+1)*(wordLength cap+wordLength N.R+1) := by
  let initialized := architectureInitResult s
  have hinit := machineSteps_architecture_init tail o s hp hh
  have hinitRAM : ∀ i : Fin N.parameterWords.length,
      initialized.memory (s.memory 5+i.val)=N.parameterWords[i.val] := by
    intro i
    have h23 : s.memory 5+i.val ≠ 23 := by omega
    have h24 : s.memory 5+i.val ≠ 24 := by omega
    have h25 : s.memory 5+i.val ≠ 25 := by omega
    have h26 : s.memory 5+i.val ≠ 26 := by omega
    have h21 : s.memory 5+i.val ≠ 21 := by omega
    have h22 : s.memory 5+i.val ≠ 22 := by omega
    simpa [initialized,architectureInitResult,MachineState.write,h21,h22,h23,h24,h25,h26] using hram i
  have hinitptr : initialized.memory 5=s.memory 5 := by simp [initialized,architectureInitResult,MachineState.write]
  have hinitone : initialized.memory 22=1 := by simp [initialized,architectureInitResult,MachineState.write]
  obtain ⟨loopSteps,mid,hfuel,hloop,hpc,hframe,hptr,hprod,hzero,hcost⟩ :=
    machineSteps_architecture_scan N tail o initialized (s.memory 5) rfl hh hinitone hbase hinitptr hinitRAM
  have hsaved (i : ℕ) (hi : i ∈ [23,24,25,26]) : mid.memory i=initialized.memory i := by
    have hbounds : 23 ≤ i ∧ i ≤ 26 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
    exact hframe.memory_eq i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hexit := machineSteps_architecture_exit tail o mid hpc (hframe.halted_eq.trans hh) hzero
  refine ⟨6+loopSteps+6,architectureExitResult mid,?_,?_,?_,?_⟩
  · have hf := N.architectureFuel_le cap hW
    omega
  · rw [machineSteps_add,machineSteps_add,hinit,Option.bind_some,hloop,Option.bind_some]
    exact hexit
  · refine ⟨rfl,hframe.halted_eq.trans hh,?_,?_,?_,hframe.input_eq,hframe.answer_eq,
      hframe.output_eq,hframe.query_eq,hframe.history_eq,?_⟩
    · intro i
      fin_cases i <;> simp [architectureExitResult,MachineState.write,hsaved,
        initialized,architectureInitResult]
    · simpa [architectureExitResult,MachineState.write,initialized,architectureInitResult] using hprod
    · simpa [architectureExitResult,MachineState.write] using hptr
    · intro i hi h5 h6 h7 h10 h15 h21 h22 h23 h24 h25 h26
      simp only [architectureExitResult,MachineState.write,h10,show i ≠ 0 by omega,
        show i ≠ 1 by omega,show i ≠ 2 by omega,show i ≠ 3 by omega,↓reduceIte]
      rw [hframe.memory_eq i hi h5 h6 h7 h10 h15 h21]
      simp [initialized,architectureInitResult,MachineState.write,h21,h22,h23,h24,h25,h26]
  · have hscan := N.architectureCost_le (s.memory 5) 1 cap hrecord hW
    have hptrcap : mid.memory 5 ≤ cap := by
      have hf := N.architecturePrefixLength_lt
      omega
    have hwptr := wordLength_mono hptrcap
    have hinitacc : initialized.memory 21=1 := by simp [initialized,architectureInitResult,MachineState.write]
    rw [hinitacc] at hcost
    simp only [Nat.one_mul] at hscan
    change mid.elapsed+architectureExitCost mid ≤ _
    have hsave23 := hsaved 23 (by simp)
    have hsave24 := hsaved 24 (by simp)
    have hsave25 := hsaved 25 (by simp)
    have hsave26 := hsaved 26 (by simp)
    simp only [architectureExitCost,hsave23,hsave24,hsave25,hsave26]
    simp [initialized,architectureInitResult,MachineState.write,architectureInitCost] at hcost ⊢
    omega

/-- Parser depth and maximum width survive the scan exactly. -/
theorem ArchitectureProductPost.parser_metadata {p n : ℕ+} {N : Layers p n}
    {s t : MachineState} (h : ArchitectureProductPost s t N) :
    t.memory 13=s.memory 13 ∧ t.memory 14=s.memory 14 := by
  constructor <;> exact h.memory_eq _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- No source record, previous circuit arena, or other heap cell is modified. -/
theorem ArchitectureProductPost.heap {p n : ℕ+} {N : Layers p n}
    {s t : MachineState} (h : ArchitectureProductPost s t N) (i : ℕ) (hi : 32 ≤ i) :
    t.memory i=s.memory i :=
  h.memory_eq i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end Autoformalization.ReLUQuadrature
