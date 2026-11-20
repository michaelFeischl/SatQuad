module

public import Autoformalization.ReLUQuadrature.MachineNeuronTermsMemory

/-! Actual header saving and canonical bias-pair reads for the source neuron term batch. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def neuronTermsSavePairs : List (ℕ × ℕ) :=
  [(1,40),(2,41),(3,42),(10,43),(13,44),(19,45),(14,47),(17,48),(19,49),(10,50)]
def neuronBiasReadInstructions : Program :=
  [.load 24 14,.literal 16 1,.add 16 14 16,.load 25 16,.copy 22 17]
def neuronBiasPrepareInstructions : Program :=
  neuronLoadMetadata 23 10++[.add 15 23 20]++neuronStoreMetadata 15 46++neuronBiasReadInstructions

theorem neuronTermsHeader_phases :
    neuronTermsHeader=neuronStoresProgram neuronTermsSavePairs++neuronBiasPrepareInstructions := by
  simp [neuronTermsHeader,neuronStoresProgram,neuronTermsSavePairs,neuronBiasPrepareInstructions,
    neuronBiasReadInstructions,List.append_assoc]

theorem neuronTermsSavePairs_length : neuronTermsSavePairs.length=10 := rfl
theorem neuronBiasPrepareInstructions_length : neuronBiasPrepareInstructions.length=12 := by decide

def neuronBiasAddResult (s : MachineState) : MachineState :=
  {s.write 15 (s.memory 23+s.memory 20) with
    pc:=34,elapsed:=s.elapsed+28+wordLength (s.memory 23)+wordLength (s.memory 20)}

theorem machineSteps_neuronBias_add (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=33) (hp : s.pc=33) (hh : s.halted=false) :
    machineSteps (pre++[.add 15 23 20]++tail) o 1 s=some (neuronBiasAddResult s) := by
  simp [machineSteps,machineStep,neuronBiasAddResult,hp,hh,hlen,instructionCost,
    Instruction.immediates,wordLength,MachineState.write]
  omega

def neuronBiasReadCost (s : MachineState) : ℕ :=
  118+2*wordLength (s.memory 14)+wordLength (s.memory (s.memory 14))+
    wordLength (s.memory 14+1)+wordLength (s.memory (s.memory 14+1))+wordLength (s.memory 17)
def neuronBiasReadResult (s : MachineState) : MachineState :=
  { (((s.write 24 (s.memory (s.memory 14))).write 16 (s.memory 14+1)).write
      25 (s.memory (s.memory 14+1))).write 22 (s.memory 17) with
    pc:=42,elapsed:=s.elapsed+neuronBiasReadCost s }

theorem machineSteps_neuronBias_read (pre tail : Program) (o : Oracle) (s : MachineState)
    (hlen : pre.length=37) (hp : s.pc=37) (hh : s.halted=false) (hP : 32 ≤ s.memory 14) :
    machineSteps (pre++neuronBiasReadInstructions++tail) o 5 s=some (neuronBiasReadResult s) := by
  have h16 : s.memory 14+1≠16 := by omega
  have h24 : s.memory 14+1≠24 := by omega
  simp [machineSteps,machineStep,neuronBiasReadInstructions,neuronBiasReadResult,neuronBiasReadCost,
    hp,hh,hlen,MachineState.write,instructionCost,Instruction.immediates,wordLength,
    List.getElem?_append,h16,h24]
  constructor
  · funext a
    by_cases ha : a=16 <;> simp [ha]
  · omega

/-- Exact twelve-command preparation consumes the real parameter sign and magnitude cells. -/
theorem machineSteps_neuronBias_prepare (pre tail : Program) (o : Oracle) (s : MachineState)
    (E P Q B q cap : ℕ) (z : ℤ) (hlen : pre.length=30) (hp : s.pc=30) (hh : s.halted=false)
    (hE : s.memory 0=E) (hP : s.memory 14=P) (hQ : s.memory (E+10)=Q)
    (hB : s.memory 20=B) (hq : s.memory 17=q)
    (hsign : s.memory P=(decide (z<0)).toNat) (hmag : s.memory (P+1)=z.natAbs)
    (hEbase : 32 ≤ E) (hPbase : 32 ≤ P) (hPE : P+2 ≤ E)
    (hEC : E+51 ≤ cap) (hQC : Q+B ≤ cap) (hqC : q ≤ cap) :
    ∃ result, machineSteps (pre++neuronBiasPrepareInstructions++tail) o 12 s=some result ∧
      result.pc=42 ∧ result.halted=false ∧ result.memory 0=E ∧ result.memory 20=B ∧
      result.memory 23=Q ∧ result.memory 22=q ∧
      result.memory 24=(decide (z<0)).toNat ∧ result.memory 25=z.natAbs ∧
      result.memory (E+46)=Q+B ∧
      (∀ i, i≠15 → i≠16 → i≠22 → i≠23 → i≠24 → i≠25 → i≠E+46 → result.memory i=s.memory i) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed ≤ s.elapsed+500*wordLength cap+wordLength z.natAbs := by
  obtain ⟨le,hload,hloadCost⟩ := machineSteps_neuronLoadMetadata_at pre
    ([.add 15 23 20]++neuronStoreMetadata 15 46++neuronBiasReadInstructions++tail)
    o s 30 23 10 hlen hp hh (by omega)
  let loaded := {neuronLoadMetadataResult s 23 10 with pc:=33,elapsed:=le}
  have lm (i : ℕ) (h16 : i≠16) (h23 : i≠23) : loaded.memory i=s.memory i := by
    simp [loaded,neuronLoadMetadataResult,MachineState.write,h16,h23]
  have l23 : loaded.memory 23=Q := by simp [loaded,neuronLoadMetadataResult,MachineState.write,hE,hQ]
  let added := neuronBiasAddResult loaded
  have am (i : ℕ) (h15 : i≠15) (h16 : i≠16) (h23 : i≠23) : added.memory i=s.memory i := by
    simp only [added,neuronBiasAddResult,MachineState.write,h15,↓reduceIte]
    exact lm i h16 h23
  have a15 : added.memory 15=Q+B := by simp [added,neuronBiasAddResult,MachineState.write,l23,lm,hB]
  have hadd := machineSteps_neuronBias_add (pre++neuronLoadMetadata 23 10)
    (neuronStoreMetadata 15 46++neuronBiasReadInstructions++tail) o loaded (by simp [hlen,neuronLoadMetadata]) rfl hh
  let preStore := pre++neuronLoadMetadata 23 10++[.add 15 23 20]
  have hpreStore : preStore.length=34 := by simp [preStore,hlen,neuronLoadMetadata]
  obtain ⟨se,hstore,hstoreCost⟩ := machineSteps_neuronStoreMetadata_at preStore
    (neuronBiasReadInstructions++tail) o added 34 15 46 hpreStore rfl hh (by decide)
  let stored := {neuronStoreMetadataResult added 15 46 with pc:=37,elapsed:=se}
  have sm (i : ℕ) (h15 : i≠15) (h16 : i≠16) (h23 : i≠23) (h46 : i≠E+46) : stored.memory i=s.memory i := by
    simp only [stored,neuronStoreMetadataResult,MachineState.write,am 0 (by decide) (by decide) (by decide),hE,h46,h16,↓reduceIte]
    exact am i h15 h16 h23
  have sp : stored.memory 14=P := (sm 14 (by decide) (by decide) (by decide) (by omega)).trans hP
  have ss : stored.memory P=(decide (z<0)).toNat :=
    (sm P (by omega) (by omega) (by omega) (by omega)).trans hsign
  have sz : stored.memory (P+1)=z.natAbs :=
    (sm (P+1) (by omega) (by omega) (by omega) (by omega)).trans hmag
  let result := neuronBiasReadResult stored
  have hread := machineSteps_neuronBias_read (preStore++neuronStoreMetadata 15 46) tail o stored
    (by simp [hpreStore,neuronStoreMetadata]) rfl hh (by omega)
  refine ⟨result,?_,rfl,hh,?_,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
  · change machineSteps (pre++neuronBiasPrepareInstructions++tail) o (3+(1+(3+5))) s=_
    simp only [neuronBiasPrepareInstructions,List.append_assoc] at hload hadd hstore hread ⊢
    simp only [preStore,List.append_assoc] at hstore hread
    rw [machineSteps_add,hload,Option.bind_some,machineSteps_add,hadd,Option.bind_some,
      machineSteps_add,hstore,Option.bind_some]
    exact hread
  · simpa [result,neuronBiasReadResult,MachineState.write] using sm 0 (by decide) (by decide) (by decide) (by omega) |>.trans hE
  · simpa [result,neuronBiasReadResult,MachineState.write] using sm 20 (by decide) (by decide) (by decide) (by omega) |>.trans hB
  · simp [result,neuronBiasReadResult,stored,neuronStoreMetadataResult,added,neuronBiasAddResult,
      loaded,neuronLoadMetadataResult,MachineState.write,hE,hQ]
  · simp [result,neuronBiasReadResult,MachineState.write,sm,hq]
  · simp [result,neuronBiasReadResult,MachineState.write,sp,ss]
  · simp [result,neuronBiasReadResult,MachineState.write,sp,sz]
  · have ha : added.memory 0=E := (am 0 (by decide) (by decide) (by decide)).trans hE
    simp [result,neuronBiasReadResult,stored,neuronStoreMetadataResult,MachineState.write,ha,a15,
      show E+46≠16 by omega,show E+46≠22 by omega,
      show E+46≠24 by omega,show E+46≠25 by omega]
  · intro i h15 h16 h22 h23 h24 h25 h46
    simp only [result,neuronBiasReadResult,MachineState.write,h16,h22,h24,h25,↓reduceIte]
    exact sm i h15 h16 h23 h46
  · have hW := wordLength_pos cap
    have hloadB := neuronLoadMetadataCost_le s 23 10 cap (by omega) (by omega) (by rw [hE,hQ]; omega)
    have hstoreB := neuronStoreMetadataCost_le added 15 46 cap (by omega)
      (by rw [am 0 (by decide) (by decide) (by decide),hE]; omega) (by rw [a15]; exact hQC)
    have hQW := wordLength_mono (show Q ≤ cap by omega)
    have hBW := wordLength_mono (show B ≤ cap by omega)
    have hPW := wordLength_mono (show P ≤ cap by omega)
    have hP1W := wordLength_mono (show P+1 ≤ cap by omega)
    have hqW := wordLength_mono hqC
    have hsigW : wordLength ((decide (z<0)).toNat)=1 := by cases decide (z<0) <;> rfl
    have hreadB : neuronBiasReadCost stored ≤ 123*wordLength cap+wordLength z.natAbs := by
      simp only [neuronBiasReadCost,sp,ss,sz,sm 17 (by decide) (by decide) (by decide) (by omega),hq,hsigW]
      omega
    change se ≤ le+28+wordLength (loaded.memory 23)+wordLength (loaded.memory 20)+
      neuronStoreMetadataCost added 15 46+9*wordLength 34 at hstoreCost
    rw [l23,lm 20 (by decide) (by decide),hB,show wordLength 34=6 from rfl] at hstoreCost
    rw [show wordLength 30=5 from rfl] at hloadCost
    change se+neuronBiasReadCost stored ≤ _
    omega

theorem neuronTermsSavePairs_valid : ∀ pair∈neuronTermsSavePairs,
    pair.1<32 ∧ pair.1≠16 ∧ 40 ≤ pair.2 ∧ pair.2 ≤ 50 ∧ pair.2≠46 := by decide

theorem neuronTermsSavePairs_distinct : neuronTermsSavePairs.Pairwise (fun a b => a.2≠b.2) := by decide

structure NeuronTermsHeaderPost (before after : MachineState) (E P Q B q : ℕ) (z : ℤ) : Prop where
  pc_eq : after.pc=42
  halted_eq : after.halted=false
  base_eq : after.memory 0=E
  width_eq : after.memory 20=B
  target_eq : after.memory 23=Q
  shift_eq : after.memory 22=q
  sign_eq : after.memory 24=(decide (z<0)).toNat
  magnitude_eq : after.memory 25=z.natAbs
  destination_eq : after.memory (E+46)=Q+B
  saved_eq : ∀ pair∈neuronTermsSavePairs, after.memory (E+pair.2)=before.memory pair.1
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, i≠15 → i≠16 → i≠22 → i≠23 → i≠24 → i≠25 →
    (i<E+40 ∨ E+51 ≤ i) → after.memory i=before.memory i

/-- Saves are executed before the bias pair is loaded; every saved slot is derived from entry registers. -/
theorem machineSteps_neuronTerms_header (tail : Program) (o : Oracle) (s : MachineState)
    (E P Q B q cap : ℕ) (z : ℤ) (hp : s.pc=0) (hh : s.halted=false)
    (hE : s.memory 0=E) (hP : s.memory 14=P) (hQ : s.memory (E+10)=Q)
    (hB : s.memory 20=B) (hq : s.memory 17=q)
    (hsign : s.memory P=(decide (z<0)).toNat) (hmag : s.memory (P+1)=z.natAbs)
    (hEbase : 32 ≤ E) (hPbase : 32 ≤ P) (hPE : P+2 ≤ E)
    (hEC : E+51 ≤ cap) (hQC : Q+B ≤ cap)
    (hvalues : ∀ pair∈neuronTermsSavePairs, s.memory pair.1 ≤ cap) :
    ∃ result, machineSteps (neuronTermsHeader++tail) o 42 s=some result ∧
      NeuronTermsHeaderPost s result E P Q B q z ∧
      result.elapsed ≤ s.elapsed+2000*wordLength cap+wordLength z.natAbs := by
  obtain ⟨r,hr,rpc,rh,rmem,ri,ra,ro,rq,rhist,rcost⟩ := machineSteps_neuronStores []
    (neuronBiasPrepareInstructions++tail) o s neuronTermsSavePairs 0 cap rfl hp hh (by omega)
    (by decide) (by
      intro pair hpair
      obtain ⟨hsrc,h16,_,h50,_⟩ := neuronTermsSavePairs_valid pair hpair
      exact ⟨hsrc,h16,by omega,hvalues pair hpair⟩)
  simp only [List.nil_append,neuronTermsSavePairs_length,Nat.reduceMul,Nat.zero_add] at hr rpc rcost
  have rl (i : ℕ) (hi : i<32) (hne : i≠16) : r.memory i=s.memory i := by
    rw [rmem]
    exact neuronStoresMemory_low s.memory neuronTermsSavePairs i (by omega) hi hne
  have rm (i : ℕ) (hne : i≠16) (hout : i<E+40 ∨ E+51 ≤ i) : r.memory i=s.memory i := by
    rw [rmem]
    apply neuronStoresMemory_outside _ _ _ (by omega) hne
    intro pair hpair
    obtain ⟨_,_,h40,h50,_⟩ := neuronTermsSavePairs_valid pair hpair
    omega
  have rs (pair : ℕ × ℕ) (hpair : pair∈neuronTermsSavePairs) : r.memory (E+pair.2)=s.memory pair.1 := by
    rw [rmem,← hE]
    exact neuronStoresMemory_get s.memory neuronTermsSavePairs (by omega)
      (fun p hp => ⟨(neuronTermsSavePairs_valid p hp).1,(neuronTermsSavePairs_valid p hp).2.1⟩)
      neuronTermsSavePairs_distinct pair hpair
  obtain ⟨result,hprepare,hpc,hh',h0,h20,h23,h22,h24,h25,h46,hmem,hi,ha,ho,hqr,hhist,hcost⟩ :=
    machineSteps_neuronBias_prepare (neuronStoresProgram neuronTermsSavePairs) tail o r E P Q B q cap z
      (by rw [neuronStoresProgram_length,neuronTermsSavePairs_length]) rpc rh
      ((rl 0 (by decide) (by decide)).trans hE) ((rl 14 (by decide) (by decide)).trans hP)
      ((rm (E+10) (by omega) (Or.inl (by omega))).trans hQ)
      ((rl 20 (by decide) (by decide)).trans hB) ((rl 17 (by decide) (by decide)).trans hq)
      ((rm P (by omega) (Or.inl (by omega))).trans hsign)
      ((rm (P+1) (by omega) (Or.inl (by omega))).trans hmag)
      hEbase hPbase hPE hEC hQC (by have h:=hvalues (17,48) (by decide); change s.memory 17 ≤ cap at h; omega)
  refine ⟨result,?_,?_,?_⟩
  · rw [neuronTermsHeader_phases]
    simp only [List.append_assoc] at hr hprepare ⊢
    rw [show (42:ℕ)=30+12 from rfl,machineSteps_add,hr,Option.bind_some]
    exact hprepare
  · refine ⟨hpc,hh',h0,h20,h23,h22,h24,h25,h46,?_,hi.trans ri,ha.trans ra,ho.trans ro,
      hqr.trans rq,hhist.trans rhist,?_⟩
    · intro pair hpair
      obtain ⟨_,_,h40,_,hne⟩ := neuronTermsSavePairs_valid pair hpair
      rw [hmem _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact rs pair hpair
    · intro i h15 h16 h22 h23 h24 h25 hout
      rw [hmem i h15 h16 h22 h23 h24 h25 (by omega)]
      exact rm i h16 hout
  · omega

structure NeuronTermsBiasPost {m N I : ℕ} (before after : MachineState)
    (base : GateChain m N) (wiring : Fin I → Fin N) (E Q B q G : ℕ) (z : ℤ) : Prop where
  pc_eq : after.pc=102
  halted_eq : after.halted=false
  base_eq : after.memory 0=E
  width_eq : after.memory 20=B
  wire_eq : after.memory 8=N+2
  gate_pointer_eq : after.memory 12=G+6
  destination_eq : after.memory (E+46)=Q+B
  saved_eq : ∀ pair∈neuronTermsSavePairs, after.memory (E+pair.2)=before.memory pair.1
  records_eq : ∀ i, i<6 →
    (base.splice (BooleanCircuit.constBits I B (signedBits B (z*(2 : ℤ)^q))).chain wiring).1.ramWords[base.ramWords.length+i]?=
      some (after.memory (G+i))
  outputs_eq : ∀ i : Fin B, after.memory (Q+i.val)=
    ((base.splice (BooleanCircuit.constBits I B (signedBits B (z*(2 : ℤ)^q))).chain wiring).2
      ((BooleanCircuit.constBits I B (signedBits B (z*(2 : ℤ)^q))).outputs i)).val
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ i, (i=0 ∨ 32 ≤ i) → (i<E+40 ∨ E+51 ≤ i) →
    (i<Q ∨ Q+B ≤ i) → (i<G ∨ G+6 ≤ i) → after.memory i=before.memory i

/-- The actual header and signed-constant program generate precisely the source's first bias term. -/
theorem machineSteps_neuronTerms_bias (tail : Program) (o : Oracle) {m N I : ℕ}
    (base : GateChain m N) (wiring : Fin I → Fin N) (s : MachineState)
    (E P Q B q G cap : ℕ) (z : ℤ) (hp : s.pc=0) (hh : s.halted=false)
    (hE : s.memory 0=E) (hP : s.memory 14=P) (hQ : s.memory (E+10)=Q)
    (hB : s.memory 20=B) (hq : s.memory 17=q) (hN : s.memory 8=N) (hG : s.memory 12=G)
    (hsign : s.memory P=(decide (z<0)).toNat) (hmag : s.memory (P+1)=z.natAbs)
    (hEbase : 32 ≤ E) (hPbase : 32 ≤ P) (hPE : P+2 ≤ E)
    (hEQ : E+64 ≤ Q) (hQG : Q+B ≤ G) (hGC : G+6 ≤ cap) (hNC : N+2 ≤ cap) (hqB : q ≤ B)
    (hvalues : ∀ pair∈neuronTermsSavePairs, s.memory pair.1 ≤ cap) :
    ∃ result, machineSteps (neuronTermsBeforeLoop++tail) o
        (42+(10*B+9*(B-q)+40+(if B=0 then 1 else 4))) s=some result ∧
      NeuronTermsBiasPost s result base wiring E Q B q G z ∧
      result.elapsed ≤ s.elapsed+10000*(B+1)*(wordLength cap+wordLength z.natAbs) := by
  obtain ⟨h,hhrun,hpost,hcost⟩ := machineSteps_neuronTerms_header
    (relocateProgram 42 signedConstantPrefix++tail) o s E P Q B q cap z hp hh hE hP hQ hB hq
    hsign hmag hEbase hPbase hPE (by omega) (by omega) hvalues
  let localFrame := {h with pc:=0,elapsed:=0}
  have hl (i : ℕ) (hi : i<15) : h.memory i=s.memory i :=
    hpost.memory_eq i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
  obtain ⟨c,hc,cpc,ch,c8,c12,crecords,ctable,cm,ci,ca,co,cq,chist,ccost⟩ :=
    machineSteps_signedConstant_splice [] o base wiring localFrame B q Q G cap z rfl hpost.halted_eq
      hpost.width_eq hpost.shift_eq hpost.target_eq hpost.sign_eq hpost.magnitude_eq
      ((hl 8 (by decide)).trans hN) ((hl 12 (by decide)).trans hG) hqB
      (by omega) hQG hGC hNC
  simp only [List.append_nil] at hc
  obtain ⟨ce,hcGlobal,hcReloc⟩ := machineSteps_relocate neuronTermsHeader signedConstantPrefix tail 42
    neuronTermsHeader_length o (10*B+9*(B-q)+40+(if B=0 then 1 else 4)) localFrame c hc h.elapsed
  have hentry : localFrame.relocate 42 h.elapsed=h := by
    change {h with pc:=42}=h
    rw [← hpost.pc_eq]
  rw [hentry] at hcGlobal
  let result := c.relocate 42 ce
  have cmh (i : ℕ) (hi : i∉signedConstantScratch) (ht : i<Q ∨ Q+B ≤ i)
      (hg : i<G ∨ G+6 ≤ i) : result.memory i=h.memory i := cm i hi ht hg
  have fm (i : ℕ) (hi : i=0 ∨ 32 ≤ i) (hmeta : i<E+40 ∨ E+51 ≤ i)
      (ht : i<Q ∨ Q+B ≤ i) (hg : i<G ∨ G+6 ≤ i) : result.memory i=s.memory i := by
    have hn : i∉signedConstantScratch := by
      rcases hi with rfl | hi
      · decide
      · exact not_mem_signedConstantScratch i hi
    rw [cmh i hn ht hg]
    exact hpost.memory_eq i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hmeta
  refine ⟨result,?_,?_,?_⟩
  · simp only [neuronTermsBeforeLoop,List.append_assoc] at hhrun hcGlobal ⊢
    rw [machineSteps_add,hhrun,Option.bind_some]
    exact hcGlobal
  · refine ⟨?_,ch,?_,?_,c8,c12,?_,?_,crecords,ctable,
      ci.trans hpost.input_eq,ca.trans hpost.answer_eq,co.trans hpost.output_eq,
      cq.trans hpost.query_eq,chist.trans hpost.history_eq,fm⟩
    · change 42+c.pc=102
      rw [cpc]
    · exact (cmh 0 (by decide) (Or.inl (by omega)) (Or.inl (by omega))).trans hpost.base_eq
    · exact (cmh 20 (by decide) (Or.inl (by omega)) (Or.inl (by omega))).trans hpost.width_eq
    · rw [cmh _ (not_mem_signedConstantScratch _ (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      exact hpost.destination_eq
    · intro pair hpair
      obtain ⟨_,_,h40,h50,_⟩ := neuronTermsSavePairs_valid pair hpair
      rw [cmh _ (not_mem_signedConstantScratch _ (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
      exact hpost.saved_eq pair hpair
  · have hW := wordLength_pos cap
    have hV := wordLength_pos z.natAbs
    have hBW := Nat.le_mul_of_pos_right B hW
    have hdelta : (if B=0 then 1 else 4) ≤ 4 := by split <;> omega
    have hfuel : 10*B+9*(B-q)+40+(if B=0 then 1 else 4) ≤ 19*B+44 := by omega
    change c.elapsed ≤ 0+6000*(B+1)*(wordLength cap+wordLength z.natAbs) at ccost
    change ce+0 ≤ h.elapsed+c.elapsed+
      (10*B+9*(B-q)+40+(if B=0 then 1 else 4))*(3*wordLength 42) at hcReloc
    rw [show wordLength 42=6 from rfl] at hcReloc
    change ce ≤ _
    nlinarith only [hcost,ccost,hcReloc,hW,hV,hBW,hfuel,Nat.zero_le (B*wordLength z.natAbs)]

end Autoformalization.ReLUQuadrature
