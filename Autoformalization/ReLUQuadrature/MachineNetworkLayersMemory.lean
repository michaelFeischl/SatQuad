module

public import Autoformalization.ReLUQuadrature.MachineNetworkLayersSteps
public import Autoformalization.ReLUQuadrature.MachineAffineLayerMemory

/-! Real outer metadata saves, source-scale read and whole-ReLU call-port preparation. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def networkLayersReluLoads : List (ℕ × ℕ) := [(15,9),(23,8),(30,16)]
def networkLayersRestoreLoads : List (ℕ × ℕ) := [(15,52),(17,53)]
theorem networkLayersReluLoads_valid : ∀ pair∈networkLayersReluLoads, pair.1<32 ∧ pair.1≠0 ∧ pair.1≠16 := by decide
theorem networkLayersReluLoads_distinct : networkLayersReluLoads.Pairwise (fun a b => a.1≠b.1) := by decide
theorem networkLayersRestoreLoads_valid : ∀ pair∈networkLayersRestoreLoads, pair.1<32 ∧ pair.1≠0 ∧ pair.1≠16 := by decide
theorem networkLayersRestoreLoads_distinct : networkLayersRestoreLoads.Pairwise (fun a b => a.1≠b.1) := by decide

theorem networkLayersPrepare_phases : networkLayersPrepare=
    neuronStoreMetadata 15 52++neuronLoadMetadata 22 3++[.add 17 17 22]++
    neuronStoreMetadata 17 53++[.copy 13 11]++neuronLoadsProgram networkLayersReluLoads := by
  simp [networkLayersPrepare,neuronLoadsProgram,networkLayersReluLoads,List.append_assoc]

theorem networkLayersRestore_phases : networkLayersRestore=
    neuronLoadsProgram networkLayersRestoreLoads++[.jump 0] := by
  simp [networkLayersRestore,neuronLoadsProgram,networkLayersRestoreLoads,List.append_assoc]

structure NetworkLayersPreparePost (before after : MachineState) (E P q f width L O M : ℕ) : Prop where
  pc_eq : after.pc=1166
  halted_eq : after.halted=false
  next_eq : after.memory (E+52)=P
  saved_scale_eq : after.memory (E+53)=q+f
  scale_eq : after.memory 17=q+f
  width_eq : after.memory 13=width
  input_eq : after.memory 15=O
  output_eq : after.memory 23=L
  mask_eq : after.memory 30=M
  memory_eq : ∀ i, i≠13 → i≠15 → i≠16 → i≠17 → i≠22 → i≠23 → i≠30 →
    i≠E+52 → i≠E+53 → after.memory i=before.memory i
  input_stream_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_stream_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev

/-- Source f is actually loaded from metadata; both controls are stored before calling ReLU. -/
theorem machineSteps_networkLayers_prepare (pre tail : Program) (o : Oracle) (s : MachineState)
    (E P q f width L O M cap : ℕ) (hlen : pre.length=1146) (hp : s.pc=1146) (hh : s.halted=false)
    (hE : s.memory 0=E) (hP : s.memory 15=P) (hq : s.memory 17=q) (hw : s.memory 11=width)
    (hf : s.memory (E+3)=f) (hL : s.memory (E+8)=L) (hO : s.memory (E+9)=O) (hM : s.memory (E+16)=M)
    (hEbase : 32≤E) (hEC : E+53≤cap) (hPC : P≤cap) (hqfC : q+f≤cap)
    (hwC : width≤cap) (hLC : L≤cap) (hOC : O≤cap) (hMC : M≤cap) :
    ∃ result, machineSteps (pre++networkLayersPrepare++tail) o 20 s=some result ∧
      NetworkLayersPreparePost s result E P q f width L O M ∧
      result.elapsed≤s.elapsed+2000*wordLength cap := by
  let suffix1 := neuronLoadMetadata 22 3++[.add 17 17 22]++neuronStoreMetadata 17 53++
    [.copy 13 11]++neuronLoadsProgram networkLayersReluLoads++tail
  obtain ⟨e1,h1,c1⟩ := machineSteps_neuronStoreMetadata_at pre suffix1 o s 1146 15 52 hlen hp hh (by decide)
  let r1 := {neuronStoreMetadataResult s 15 52 with pc:=1149,elapsed:=e1}
  have m1 (i : ℕ) (h16 : i≠16) (h52 : i≠E+52) : r1.memory i=s.memory i := by
    simp only [r1,neuronStoreMetadataResult,MachineState.write,hE,h16,h52,↓reduceIte]
  let pre2 := pre++neuronStoreMetadata 15 52
  have pre2Length : pre2.length=1149 := by simp [pre2,hlen,neuronStoreMetadata]
  obtain ⟨e2,h2,c2⟩ := machineSteps_neuronLoadMetadata_at pre2
    ([.add 17 17 22]++neuronStoreMetadata 17 53++[.copy 13 11]++neuronLoadsProgram networkLayersReluLoads++tail)
    o r1 1149 22 3 pre2Length rfl hh (by rw [m1 0 (by decide) (by omega),hE]; exact hEbase)
  let r2 := {neuronLoadMetadataResult r1 22 3 with pc:=1152,elapsed:=e2}
  have m2 (i : ℕ) (h16 : i≠16) (h22 : i≠22) (h52 : i≠E+52) : r2.memory i=s.memory i := by
    simp only [r2,neuronLoadMetadataResult,MachineState.write,h16,h22,↓reduceIte]
    exact m1 i h16 h52
  have r2q : r2.memory 17=q := (m2 17 (by decide) (by decide) (by omega)).trans hq
  have r2f : r2.memory 22=f := by
    simp only [r2,neuronLoadMetadataResult,MachineState.write,↓reduceIte]
    rw [m1 0 (by decide) (by omega),hE,m1 _ (by omega) (by omega),hf]
  let pre3 := pre2++neuronLoadMetadata 22 3
  have pre3Length : pre3.length=1152 := by simp [pre3,pre2Length,neuronLoadMetadata]
  let r3 := networkLayersScaleResult r2
  have h3 := machineSteps_networkLayers_scale pre3
    (neuronStoreMetadata 17 53++[.copy 13 11]++neuronLoadsProgram networkLayersReluLoads++tail)
    o r2 pre3Length rfl hh
  have m3 (i : ℕ) (h16 : i≠16) (h17 : i≠17) (h22 : i≠22) (h52 : i≠E+52) : r3.memory i=s.memory i := by
    simp only [r3,networkLayersScaleResult,MachineState.write,h17,↓reduceIte]
    exact m2 i h16 h22 h52
  have r3q : r3.memory 17=q+f := by simp [r3,networkLayersScaleResult,MachineState.write,r2q,r2f]
  let pre4 := pre3++[.add 17 17 22]
  have pre4Length : pre4.length=1153 := by simp [pre4,pre3Length]
  obtain ⟨e4,h4,c4⟩ := machineSteps_neuronStoreMetadata_at pre4
    ([.copy 13 11]++neuronLoadsProgram networkLayersReluLoads++tail) o r3 1153 17 53 pre4Length rfl hh (by decide)
  let r4 := {neuronStoreMetadataResult r3 17 53 with pc:=1156,elapsed:=e4}
  have r30 : r3.memory 0=E := (m3 0 (by decide) (by decide) (by decide) (by omega)).trans hE
  have m4 (i : ℕ) (h16 : i≠16) (h17 : i≠17) (h22 : i≠22) (h52 : i≠E+52) (h53 : i≠E+53) : r4.memory i=s.memory i := by
    simp only [r4,neuronStoreMetadataResult,MachineState.write,r30,h16,h53,↓reduceIte]
    exact m3 i h16 h17 h22 h52
  let pre5 := pre4++neuronStoreMetadata 17 53
  have pre5Length : pre5.length=1156 := by simp [pre5,pre4Length,neuronStoreMetadata]
  let r5 := networkLayersWidthResult r4
  have h5 := machineSteps_networkLayers_width pre5 (neuronLoadsProgram networkLayersReluLoads++tail)
    o r4 pre5Length rfl hh
  have m5 (i : ℕ) (h13 : i≠13) (h16 : i≠16) (h17 : i≠17) (h22 : i≠22) (h52 : i≠E+52) (h53 : i≠E+53) :
      r5.memory i=s.memory i := by
    simp only [r5,networkLayersWidthResult,MachineState.write,h13,↓reduceIte]
    exact m4 i h16 h17 h22 h52 h53
  have r50 : r5.memory 0=E := (m5 0 (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)).trans hE
  have r5meta (off : ℕ) (hoff : off<52) : r5.memory (E+off)=s.memory (E+off) :=
    m5 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let pre6 := pre5++[.copy 13 11]
  have pre6Length : pre6.length=1157 := by simp [pre6,pre5Length]
  obtain ⟨result,h6,rpc,rh,rm,ri,ra,ro,rquery,rhist,rcost⟩ := machineSteps_affineLoads pre6 tail o r5
    networkLayersReluLoads 1157 cap pre6Length rfl hh (by omega) (by decide) (by decide)
    (by
      intro pair hpair
      simp only [networkLayersReluLoads,List.mem_cons,List.not_mem_nil,or_false] at hpair
      rcases hpair with rfl | rfl | rfl <;>
        simp only [r50,r5meta 9 (by decide),r5meta 8 (by decide),r5meta 16 (by decide),hL,hO,hM] <;> omega)
  have finalLow (i : ℕ) (h15 : i≠15) (h16 : i≠16) (h23 : i≠23) (h30 : i≠30) : result.memory i=r5.memory i := by
    rw [rm,neuronLoadsMemory_outside r5.memory networkLayersReluLoads i h16]
    intro pair hpair
    simp only [networkLayersReluLoads,List.mem_cons,List.not_mem_nil,or_false] at hpair
    rcases hpair with rfl | rfl | rfl <;> assumption
  have finalPort (pair : ℕ × ℕ) (hpair : pair∈networkLayersReluLoads) : result.memory pair.1=r5.memory (E+pair.2) := by
    rw [rm,neuronLoadsMemory_get r5.memory networkLayersReluLoads (by omega)
      networkLayersReluLoads_valid networkLayersReluLoads_distinct pair hpair,r50]
  refine ⟨result,?_,?_,?_⟩
  · change machineSteps _ o (3+(3+(1+(3+(1+9))))) s=_
    simp only [networkLayersPrepare_phases,suffix1,pre2,pre3,pre4,pre5,pre6,List.append_assoc] at h1 h2 h3 h4 h5 h6 ⊢
    rw [machineSteps_add,h1,Option.bind_some,machineSteps_add,h2,Option.bind_some,
      machineSteps_add,h3,Option.bind_some,machineSteps_add,h4,Option.bind_some,
      machineSteps_add,h5,Option.bind_some]
    exact h6
  · refine ⟨?_,rh,?_,?_,?_,?_,?_,?_,?_,?_,ri,ra,ro,rquery,rhist⟩
    · simpa [networkLayersReluLoads] using rpc
    · rw [finalLow _ (by omega) (by omega) (by omega) (by omega)]
      simp only [r5,networkLayersWidthResult,r4,neuronStoreMetadataResult,r3,networkLayersScaleResult,
        r2,neuronLoadMetadataResult,r1,neuronStoreMetadataResult,MachineState.write,hE,hP]
      simp (disch := omega)
    · rw [finalLow _ (by omega) (by omega) (by omega) (by omega)]
      simp only [r5,networkLayersWidthResult,r4,neuronStoreMetadataResult,MachineState.write,r30,r3q]
      simp (disch := omega)
    · rw [finalLow 17 (by decide) (by decide) (by decide) (by decide)]
      simp only [r5,networkLayersWidthResult,r4,neuronStoreMetadataResult,MachineState.write,r30,r3q]
      simp (disch := omega)
    · rw [finalLow 13 (by decide) (by decide) (by decide) (by decide)]
      simp only [r5,networkLayersWidthResult,MachineState.write,↓reduceIte]
      exact (m4 11 (by decide) (by decide) (by decide) (by omega) (by omega)).trans hw
    · exact (finalPort (15,9) (by simp [networkLayersReluLoads])).trans ((r5meta 9 (by decide)).trans hO)
    · exact (finalPort (23,8) (by simp [networkLayersReluLoads])).trans ((r5meta 8 (by decide)).trans hL)
    · exact (finalPort (30,16) (by simp [networkLayersReluLoads])).trans ((r5meta 16 (by decide)).trans hM)
    · intro i h13 h15 h16 h17 h22 h23 h30 h52 h53
      exact (finalLow i h15 h16 h23 h30).trans (m5 i h13 h16 h17 h22 h52 h53)
  · have hW := wordLength_pos cap
    have cb1 := neuronStoreMetadataCost_le s 15 52 cap (by omega) (by rw [hE]; omega) (by rw [hP]; exact hPC)
    have cb2 := neuronLoadMetadataCost_le r1 22 3 cap (by omega)
      (by rw [m1 0 (by decide) (by omega),hE]; omega)
      (by rw [m1 0 (by decide) (by omega),hE,m1 _ (by omega) (by omega),hf]; omega)
    have cb4 := neuronStoreMetadataCost_le r3 17 53 cap (by omega) (by rw [r30]; exact hEC) (by rw [r3q]; exact hqfC)
    have hqw := wordLength_mono (show q≤cap by omega)
    have hfw := wordLength_mono (show f≤cap by omega)
    have hww := wordLength_mono hwC
    rw [show wordLength 1146=11 from rfl] at c1
    change e2 ≤ e1+neuronLoadMetadataCost r1 22 3+9*wordLength 1149 at c2
    rw [show wordLength 1149=11 from rfl] at c2
    change e4 ≤ e2+39+wordLength (r2.memory 17)+wordLength (r2.memory 22)+
      neuronStoreMetadataCost r3 17 53+9*wordLength 1153 at c4
    rw [r2q,r2f,show wordLength 1153=11 from rfl] at c4
    change result.elapsed ≤ e4+32+wordLength (r4.memory 11)+300*3*wordLength cap at rcost
    rw [m4 11 (by decide) (by decide) (by decide) (by omega) (by omega),hw] at rcost
    omega

structure NetworkLayersRestorePost (before after : MachineState) (P q : ℕ) : Prop where
  pc_eq : after.pc=0
  halted_eq : after.halted=false
  next_eq : after.memory 15=P
  scale_eq : after.memory 17=q
  memory_eq : ∀ i, i≠15 → i≠16 → i≠17 → after.memory i=before.memory i
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev

/-- Reload both actual saved controls and execute the actual jump to the next affine stage. -/
theorem machineSteps_networkLayers_restore (pre tail : Program) (o : Oracle) (s : MachineState)
    (E P q cap : ℕ) (hlen : pre.length=1227) (hp : s.pc=1227) (hh : s.halted=false)
    (hE : s.memory 0=E) (hP : s.memory (E+52)=P) (hq : s.memory (E+53)=q)
    (hEbase : 32≤E) (hEC : E+53≤cap) (hPC : P≤cap) (hqC : q≤cap) :
    ∃ result, machineSteps (pre++networkLayersRestore++tail) o 7 s=some result ∧
      NetworkLayersRestorePost s result P q ∧ result.elapsed≤s.elapsed+700*wordLength cap := by
  obtain ⟨r,hr,rpc,rh,rm,ri,ra,ro,rquery,rhist,rcost⟩ := machineSteps_affineLoads pre
    ([.jump 0]++tail) o s networkLayersRestoreLoads 1227 cap hlen hp hh (by omega) (by decide) (by decide)
    (by
      intro pair hpair
      simp only [networkLayersRestoreLoads,List.mem_cons,List.not_mem_nil,or_false] at hpair
      rcases hpair with rfl | rfl <;> simp only [hE,hP,hq] <;> omega)
  have r1233 : r.pc=1233 := by simpa [networkLayersRestoreLoads] using rpc
  have hreturn := machineSteps_networkLayers_repeat (pre++neuronLoadsProgram networkLayersRestoreLoads)
    tail o r (by simp [hlen,neuronLoadsProgram_length,networkLayersRestoreLoads]) r1233 rh
  let result := {r with pc:=0,elapsed:=r.elapsed+25}
  have port (pair : ℕ × ℕ) (hpair : pair∈networkLayersRestoreLoads) : result.memory pair.1=s.memory (E+pair.2) := by
    change r.memory pair.1=_
    rw [rm,neuronLoadsMemory_get s.memory networkLayersRestoreLoads (by omega)
      networkLayersRestoreLoads_valid networkLayersRestoreLoads_distinct pair hpair,hE]
  refine ⟨result,?_,?_,?_⟩
  · change machineSteps _ o (6+1) s=_
    have hlen6 : 3*networkLayersRestoreLoads.length=6 := rfl
    rw [hlen6] at hr
    simp only [networkLayersRestore_phases,List.append_assoc] at hr hreturn ⊢
    rw [machineSteps_add,hr,Option.bind_some]
    exact hreturn
  · refine ⟨rfl,rh,(port (15,52) (by simp [networkLayersRestoreLoads])).trans hP,
      (port (17,53) (by simp [networkLayersRestoreLoads])).trans hq,?_,ri,ra,ro,rquery,rhist⟩
    intro i h15 h16 h17
    change r.memory i=_
    rw [rm,neuronLoadsMemory_outside s.memory networkLayersRestoreLoads i h16]
    intro pair hpair
    simp only [networkLayersRestoreLoads,List.mem_cons,List.not_mem_nil,or_false] at hpair
    rcases hpair with rfl | rfl <;> assumption
  · have hW := wordLength_pos cap
    change r.elapsed≤s.elapsed+300*2*wordLength cap at rcost
    change r.elapsed+25≤_
    omega

end Autoformalization.ReLUQuadrature
