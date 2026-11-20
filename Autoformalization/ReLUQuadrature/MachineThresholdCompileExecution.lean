module

public import Autoformalization.ReLUQuadrature.MachineThresholdCompileFinish

/-! Actual metadata preparation, threshold-reference stores, comparator generation and backend setup. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def thresholdCompileScratch : List ℕ := 0::1::6::16::17::18::19::20::comparatorScratch

theorem not_mem_thresholdCompileScratch (a : ℕ) (ha : 32≤a) : a∉thresholdCompileScratch := by
  simp only [thresholdCompileScratch,comparatorScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
  omega

structure ThresholdCompilePost (before after : MachineState) (m k L A G N : ℕ)
    (right : Fin k → ℕ) : Prop where
  pc_eq : after.pc=250
  halted_eq : after.halted=false
  grid_eq : after.memory 0=m
  precision_eq : after.memory 1=k
  primary_eq : after.memory 16=m+k
  wires_eq : after.memory 17=N+1+17*k
  gates_eq : after.memory 18=N+1+17*k-(m+k)
  arena_eq : after.memory 19=A
  output_eq : after.memory 20=N+17*k
  wire_eq : after.memory 8=N+1+17*k
  pointer_eq : after.memory 12=G+3+51*k
  records_eq : ∀ i (hi : i<(comparatorWords k N (fun j => m+j.val) right).length),
    after.memory (G+i)=(comparatorWords k N (fun j => m+j.val) right)[i]
  memory_eq : ∀ a, a∉thresholdCompileScratch → (a<L ∨ L+k≤a) →
    (a<G ∨ G+3+51*k≤a) → after.memory a=before.memory a
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_buffer_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev

theorem machineSteps_thresholdCompile (tail : Program) (o : Oracle) (s : MachineState)
    (E m k L R A G N cap : ℕ) (right : Fin k → ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (h0 : s.memory 0=E)
    (h8 : s.memory 8=N) (h12 : s.memory 12=G) (h18 : s.memory 18=R)
    (hE : 32≤E) (hm : s.memory E=m) (hk : s.memory (E+1)=k)
    (hL : s.memory (E+8)=L) (hA : s.memory (E+20)=A)
    (hmeta : E+21≤L) (hLA : L+k≤A) (hAG : A≤G) (hLR : L+k≤R) (hRG : R+k≤G)
    (hprimary : m+k≤N) (hGC : G+3+51*k≤cap) (hNC : N+1+17*k≤cap)
    (hright : ∀ i : Fin k, s.memory (R+i.val)=right i) (hrightC : ∀ i, right i≤cap) :
    ∃ r, machineSteps (thresholdCompilePrefix++tail) o (210*k+42) s=some r ∧
      ThresholdCompilePost s r m k L A G N right ∧
      r.elapsed≤s.elapsed+40000*(k+1)*wordLength cap := by
  obtain ⟨head,hhead,hpc,hh',h4,h5,h6,hframe,hi,ha,ho,hq,hist,hcost⟩ :=
    machineSteps_thresholdRange_setup
      (relocateProgram 9 rangeFillPrefix++(thresholdCompareSetup++
        (relocateProgram 21 comparatorMachinePrefix++(thresholdFinish++tail)))) o s E m k L cap
      hp hh h0 hE hm hk hL (by omega) (by omega) (by omega) (by omega)
  let rangeFrame := {head with pc:=0,elapsed:=0}
  obtain ⟨range,hrange,rpc,rh,r4,r5,r6,r7,rvalues,rframe,ri,ra,ro,rq,rhist,rcost⟩ :=
    machineSteps_rangeFill [] o rangeFrame k L m cap rfl hh' h4 h5 h6 (by omega) (by omega) (by omega)
  simp only [List.append_nil] at hrange
  obtain ⟨rangeTime,hrelRange,rangeReloc⟩ := machineSteps_relocate thresholdRangeSetup rangeFillPrefix
    (thresholdCompareSetup++(relocateProgram 21 comparatorMachinePrefix++(thresholdFinish++tail)))
    9 thresholdRangeSetup_length o (6*k+2) rangeFrame range hrange head.elapsed
  have rangeEntry : rangeFrame.relocate 9 head.elapsed=head := by
    change {head with pc:=9}=head
    rw [←hpc]
  rw [rangeEntry] at hrelRange
  let ranged := range.relocate 9 rangeTime
  have rangedPc : ranged.pc=16 := by change 9+range.pc=16; omega
  have rangedKeep (a : ℕ) (hreg : a<4 ∨ 7<a) (h16a : a≠16) (hout : a<L ∨ L+k≤a) :
      ranged.memory a=s.memory a := by
    change range.memory a=s.memory a
    rw [rframe a hreg hout]
    exact hframe a (by omega) (by omega) (by omega) h16a
  let midPre := thresholdRangeSetup++relocateProgram 9 rangeFillPrefix
  have midLen : midPre.length=16 := by simp [midPre,thresholdRangeSetup_length,rangeFillPrefix_length]
  obtain ⟨mid,hmid,mpc,mh,m4,m5,m7,mframe,mi,ma,mo,mq,mhist,mcost⟩ :=
    machineSteps_thresholdCompare_setup midPre (relocateProgram 21 comparatorMachinePrefix++(thresholdFinish++tail))
      o ranged E k (L+k) R cap midLen rangedPc rh
      ((rangedKeep 0 (by omega) (by decide) (Or.inl (by omega))).trans h0) r5
      ((rangedKeep 18 (by omega) (by decide) (Or.inl (by omega))).trans h18) hE
      ((rangedKeep (E+1) (by omega) (by omega) (Or.inl (by omega))).trans hk)
      (by omega) (by omega) (by omega) (by omega)
  have midKeep (a : ℕ) (hreg : a<4 ∨ 7<a) (h16a : a≠16) (hout : a<L ∨ L+k≤a) :
      mid.memory a=s.memory a :=
    (mframe a (by omega) (by omega) (by omega) h16a).trans (rangedKeep a hreg h16a hout)
  have midLeft (i : Fin k) : mid.memory (L+i.val)=m+i.val := by
    rw [mframe _ (by omega) (by omega) (by omega) (by omega)]
    exact rvalues i
  have midRight (i : Fin k) : mid.memory (R+i.val)=right i :=
    (midKeep _ (by omega) (by omega) (Or.inr (by omega))).trans (hright i)
  let compareFrame := {mid with pc:=0,elapsed:=0}
  obtain ⟨comp,hcomp,post,ccost⟩ := machineSteps_comparator [] o compareFrame k L R G N cap
    (fun i => m+i.val) right rfl mh m4 m5 m7
    ((midKeep 8 (by omega) (by decide) (Or.inl (by omega))).trans h8)
    ((midKeep 12 (by omega) (by decide) (Or.inl (by omega))).trans h12)
    (by omega) (by omega) (by omega) (by omega) hRG hGC hNC midLeft midRight
    (by intro i; have hi := i.isLt; omega) hrightC
  simp only [List.append_nil] at hcomp
  obtain ⟨compareTime,hrelCompare,compareReloc⟩ := machineSteps_relocate thresholdBeforeCompare comparatorMachinePrefix
    (thresholdFinish++tail) 21 thresholdBeforeCompare_length o (204*k+14) compareFrame comp hcomp mid.elapsed
  have compareEntry : compareFrame.relocate 21 mid.elapsed=mid := by
    change {mid with pc:=21}=mid
    rw [←mpc]
  rw [compareEntry] at hrelCompare
  let compared := comp.relocate 21 compareTime
  have comparedPc : compared.pc=238 := by change 21+comp.pc=238; rw [post.pc_eq]
  have compareMeta (a : ℕ) (ha : 32≤a) (hbefore : a<L) : compared.memory a=s.memory a :=
    (post.memory_eq a (not_mem_comparatorScratch a ha) (Or.inl (by omega))).trans
      (midKeep a (by omega) (by omega) (Or.inl hbefore))
  have compareZero : compared.memory 0=E :=
    (post.memory_eq 0 (by decide) (Or.inl (by omega))).trans
      ((midKeep 0 (by omega) (by decide) (Or.inl (by omega))).trans h0)
  obtain ⟨result,hfinish,fpc,fh,f0,f1,f16,f17,f18,f19,f20,fframe,fi,fa,fo,fq,fhist,fcost⟩ :=
    machineSteps_thresholdFinish thresholdBeforeFinish tail o compared E m k A (N+1+17*k) (N+17*k) cap
      thresholdBeforeFinish_length comparedPc post.halted_eq compareZero post.wire_eq post.output_eq hE
      ((compareMeta E hE (by omega)).trans hm)
      ((compareMeta (E+1) (by omega) (by omega)).trans hk)
      ((compareMeta (E+20) (by omega) (by omega)).trans hA)
      (by omega) (by omega) (by omega) hNC (by omega)
  have finishHigh (a : ℕ) (ha : 32≤a) : result.memory a=compared.memory a := by
    apply fframe
    simp only [thresholdFinishScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
    omega
  refine ⟨result,?_,?_,?_⟩
  · have hhead' : machineSteps (thresholdCompilePrefix++tail) o 9 s=some head := by
      simpa only [thresholdCompilePrefix,thresholdBeforeFinish,thresholdBeforeCompare,List.append_assoc] using hhead
    have hrange' : machineSteps (thresholdCompilePrefix++tail) o (6*k+2) head=some ranged := by
      simpa only [thresholdCompilePrefix,thresholdBeforeFinish,thresholdBeforeCompare,List.append_assoc] using hrelRange
    have hmid' : machineSteps (thresholdCompilePrefix++tail) o 5 ranged=some mid := by
      simpa only [midPre,thresholdCompilePrefix,thresholdBeforeFinish,thresholdBeforeCompare,List.append_assoc] using hmid
    have hcomp' : machineSteps (thresholdCompilePrefix++tail) o (204*k+14) mid=some compared := by
      simpa only [thresholdCompilePrefix,thresholdBeforeFinish,List.append_assoc] using hrelCompare
    have hfinish' : machineSteps (thresholdCompilePrefix++tail) o 12 compared=some result := by
      simpa only [thresholdCompilePrefix,List.append_assoc] using hfinish
    rw [show 210*k+42=9+((6*k+2)+(5+((204*k+14)+12))) by omega,
      machineSteps_add,hhead',Option.bind_some,machineSteps_add,hrange',Option.bind_some,
      machineSteps_add,hmid',Option.bind_some,machineSteps_add,hcomp',Option.bind_some]
    exact hfinish'
  · refine ⟨fpc,fh,f0,f1,f16,f17,f18,f19,f20,?_,?_,?_,?_,
      fi.trans (post.input_eq.trans (mi.trans (ri.trans hi))),
      fa.trans (post.answer_eq.trans (ma.trans (ra.trans ha))),
      fo.trans (post.output_buffer_eq.trans (mo.trans (ro.trans ho))),
      fq.trans (post.query_eq.trans (mq.trans (rq.trans hq))),
      fhist.trans (post.history_eq.trans (mhist.trans (rhist.trans hist)))⟩
    · exact (fframe 8 (by decide)).trans post.wire_eq
    · exact (fframe 12 (by decide)).trans post.pointer_eq
    · intro i hi
      rw [finishHigh _ (by omega)]
      exact post.records_eq i hi
    · intro a ha hout hrec
      have hc : a∉comparatorScratch := by
        clear * - ha
        simp only [thresholdCompileScratch,List.mem_cons,not_or] at ha
        tauto
      have hf : a∉thresholdFinishScratch := by
        clear * - ha
        simp only [thresholdCompileScratch,thresholdFinishScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at ha ⊢
        tauto
      have hreg : a<4 ∨ 7<a := by
        clear * - ha
        simp only [thresholdCompileScratch,comparatorScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
        omega
      have h16a : a≠16 := by
        clear * - ha
        simp only [thresholdCompileScratch,List.mem_cons,not_or] at ha
        tauto
      exact (fframe a hf).trans ((post.memory_eq a hc hrec).trans
        (midKeep a hreg h16a hout))
  · have W := wordLength_pos cap
    have kW := Nat.mul_le_mul_left k W
    change range.elapsed≤0+150*(k+1)*wordLength cap at rcost
    change rangeTime+0≤head.elapsed+range.elapsed+(6*k+2)*(3*wordLength 9) at rangeReloc
    change mid.elapsed≤rangeTime+200*wordLength cap at mcost
    change comp.elapsed≤0+26000*(k+1)*wordLength cap at ccost
    change compareTime+0≤mid.elapsed+comp.elapsed+(204*k+14)*(3*wordLength 21) at compareReloc
    change result.elapsed≤compareTime+600*wordLength cap at fcost
    rw [show wordLength 9=4 from rfl] at rangeReloc
    rw [show wordLength 21=5 from rfl] at compareReloc
    nlinarith only [hcost,rcost,rangeReloc,mcost,ccost,compareReloc,fcost,W,kW]

end Autoformalization.ReLUQuadrature
