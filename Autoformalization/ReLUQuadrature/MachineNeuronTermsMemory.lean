module

public import Autoformalization.ReLUQuadrature.MachineNeuronTermsSteps

/-! Actual bounded metadata sequences and their complete RAM frames. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

def neuronStoreMemoryStep (memory : ℕ → ℕ) (pair : ℕ × ℕ) : ℕ → ℕ :=
  fun i => if i=memory 0+pair.2 then memory pair.1 else
    if i=16 then memory 0+pair.2 else memory i

def neuronStoresMemory : (ℕ → ℕ) → List (ℕ × ℕ) → (ℕ → ℕ)
  | memory,[] => memory
  | memory,pair::pairs => neuronStoresMemory (neuronStoreMemoryStep memory pair) pairs

def neuronStoresProgram (pairs : List (ℕ × ℕ)) : Program :=
  pairs.flatMap (fun pair => neuronStoreMetadata pair.1 pair.2)

theorem neuronStoresProgram_length (pairs : List (ℕ × ℕ)) : (neuronStoresProgram pairs).length=3*pairs.length := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih => simp [neuronStoresProgram,List.flatMap_cons,neuronStoreMetadata] at ih ⊢; omega

theorem neuronStoreMemoryStep_low (memory : ℕ → ℕ) (pair : ℕ × ℕ) (i : ℕ)
    (hE : 32 ≤ memory 0) (hi : i<32) (hne : i≠16) :
    neuronStoreMemoryStep memory pair i=memory i := by
  simp only [neuronStoreMemoryStep,show i≠memory 0+pair.2 by omega,hne,↓reduceIte]

theorem neuronStoresMemory_low (memory : ℕ → ℕ) (pairs : List (ℕ × ℕ)) (i : ℕ)
    (hE : 32 ≤ memory 0) (hi : i<32) (hne : i≠16) :
    neuronStoresMemory memory pairs i=memory i := by
  induction pairs generalizing memory with
  | nil => rfl
  | cons pair pairs ih =>
    change neuronStoresMemory (neuronStoreMemoryStep memory pair) pairs i=_
    rw [ih _ (by rw [neuronStoreMemoryStep_low memory pair 0 hE (by decide) (by decide)]; exact hE)]
    exact neuronStoreMemoryStep_low memory pair i hE hi hne

theorem neuronStoresMemory_outside (memory : ℕ → ℕ) (pairs : List (ℕ × ℕ)) (i : ℕ)
    (hE : 32 ≤ memory 0) (hne : i≠16) (hout : ∀ pair∈pairs, i≠memory 0+pair.2) :
    neuronStoresMemory memory pairs i=memory i := by
  induction pairs generalizing memory with
  | nil => rfl
  | cons pair pairs ih =>
    have hzero := neuronStoreMemoryStep_low memory pair 0 hE (by decide) (by decide)
    change neuronStoresMemory (neuronStoreMemoryStep memory pair) pairs i=_
    rw [ih _ (by rw [hzero]; exact hE) (by intro p hp; rw [hzero]; exact hout p (by simp [hp]))]
    simp only [neuronStoreMemoryStep,hout pair (by simp),hne,↓reduceIte]

/-- Distinct metadata destinations retain each original low-register value. -/
theorem neuronStoresMemory_get (memory : ℕ → ℕ) (pairs : List (ℕ × ℕ))
    (hE : 32 ≤ memory 0) (hs : ∀ pair∈pairs, pair.1<32 ∧ pair.1≠16)
    (hu : pairs.Pairwise (fun a b => a.2≠b.2)) (pair : ℕ × ℕ) (hp : pair∈pairs) :
    neuronStoresMemory memory pairs (memory 0+pair.2)=memory pair.1 := by
  induction pairs generalizing memory with
  | nil => simp at hp
  | cons head pairs ih =>
    obtain ⟨hne,hu⟩ := List.pairwise_cons.mp hu
    have hzero := neuronStoreMemoryStep_low memory head 0 hE (by decide) (by decide)
    rcases List.mem_cons.mp hp with he | hp
    · subst pair
      change neuronStoresMemory (neuronStoreMemoryStep memory head) pairs (memory 0+head.2)=_
      rw [neuronStoresMemory_outside _ _ _ (by rw [hzero]; exact hE) (by omega)
        (by intro p hp; rw [hzero]; have h:=hne p hp; omega)]
      simp only [neuronStoreMemoryStep,↓reduceIte]
    · have he := ih (neuronStoreMemoryStep memory head) (by rw [hzero]; exact hE)
        (by intro p hp; exact hs p (by simp [hp])) hu hp
      rw [hzero] at he
      change neuronStoresMemory (neuronStoreMemoryStep memory head) pairs (memory 0+pair.2)=_
      rw [he]
      obtain ⟨hlo,h16⟩ := hs pair (by simp [hp])
      exact neuronStoreMemoryStep_low memory head pair.1 hE hlo h16

/-- Every metadata save is a genuine literal/add/store block, with all addressing charged. -/
theorem machineSteps_neuronStores (pre tail : Program) (o : Oracle) (s : MachineState)
    (pairs : List (ℕ × ℕ)) (pc cap : ℕ) (hlen : pre.length=pc) (hp : s.pc=pc)
    (hh : s.halted=false) (hE : 32 ≤ s.memory 0) (hpc : pc+3*pairs.length ≤ 1024)
    (hvalues : ∀ pair∈pairs, pair.1<32 ∧ pair.1≠16 ∧
      s.memory 0+pair.2 ≤ cap ∧ s.memory pair.1 ≤ cap) :
    ∃ result, machineSteps (pre++neuronStoresProgram pairs++tail) o (3*pairs.length) s=some result ∧
      result.pc=pc+3*pairs.length ∧ result.halted=false ∧
      result.memory=neuronStoresMemory s.memory pairs ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed ≤ s.elapsed+150*pairs.length*wordLength cap := by
  induction pairs generalizing s pre pc with
  | nil => exact ⟨s,by simp [neuronStoresProgram,machineSteps],by simpa using hp,hh,rfl,rfl,rfl,rfl,rfl,rfl,by simp⟩
  | cons pair pairs ih =>
    obtain ⟨hsrc,hne,haddr,hval⟩ := hvalues pair (by simp)
    obtain ⟨e,hr,hcost⟩ := machineSteps_neuronStoreMetadata_at pre (neuronStoresProgram pairs++tail)
      o s pc pair.1 pair.2 hlen hp hh hne
    let r := {neuronStoreMetadataResult s pair.1 pair.2 with pc:=pc+3,elapsed:=e}
    have rm : r.memory=neuronStoreMemoryStep s.memory pair := rfl
    have rl (i : ℕ) (hi : i<32) (hne : i≠16) : r.memory i=s.memory i :=
      neuronStoreMemoryStep_low s.memory pair i hE hi hne
    obtain ⟨result,hresult,hresultpc,hresulth,hresultmem,hi,ha,ho,hq,hhist,hresultcost⟩ :=
      ih (pre++neuronStoreMetadata pair.1 pair.2) r (pc+3)
        (by simp [hlen,neuronStoreMetadata]) rfl hh (by rw [rl 0 (by decide) (by decide)]; exact hE)
        (by simp only [List.length_cons] at hpc; omega)
        (by
          intro p hmem
          obtain ⟨hps,hpn,hpa,hpv⟩ := hvalues p (by simp [hmem])
          refine ⟨hps,hpn,?_,?_⟩
          · rw [rl 0 (by decide) (by decide)]; exact hpa
          · rw [rl p.1 hps hpn]; exact hpv)
    refine ⟨result,?_,?_,hresulth,?_,hi,ha,ho,hq,hhist,?_⟩
    · simp only [neuronStoresProgram,List.flatMap_cons,List.length_cons,Nat.mul_succ,List.append_assoc] at hr hresult ⊢
      rw [show 3*pairs.length+3=3+3*pairs.length by omega,machineSteps_add,hr,Option.bind_some]
      exact hresult
    · simp only [List.length_cons]
      omega
    · rw [hresultmem,rm]
      rfl
    · have hw := wordLength_pos cap
      have hcap : 32 ≤ cap := by omega
      have hc := neuronStoreMetadataCost_le s pair.1 pair.2 cap (by omega) haddr hval
      have hpcW := wordLength_mono (show pc ≤ 1024 by simp only [List.length_cons] at hpc; omega)
      change wordLength pc ≤ 11 at hpcW
      change result.elapsed ≤ e+150*pairs.length*wordLength cap at hresultcost
      simp only [List.length_cons]
      nlinarith only [hc,hcost,hresultcost,hpcW,hw]

def neuronLoadMemoryStep (memory : ℕ → ℕ) (pair : ℕ × ℕ) : ℕ → ℕ :=
  fun i => if i=pair.1 then memory (memory 0+pair.2) else
    if i=16 then memory 0+pair.2 else memory i

def neuronLoadsMemory : (ℕ → ℕ) → List (ℕ × ℕ) → (ℕ → ℕ)
  | memory,[] => memory
  | memory,pair::pairs => neuronLoadsMemory (neuronLoadMemoryStep memory pair) pairs

def neuronLoadsProgram (pairs : List (ℕ × ℕ)) : Program :=
  pairs.flatMap (fun pair => neuronLoadMetadata pair.1 pair.2)

theorem neuronLoadsProgram_length (pairs : List (ℕ × ℕ)) : (neuronLoadsProgram pairs).length=3*pairs.length := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih => simp [neuronLoadsProgram,List.flatMap_cons,neuronLoadMetadata] at ih ⊢; omega

theorem neuronLoadMemoryStep_zero (memory : ℕ → ℕ) (pair : ℕ × ℕ) (hd : pair.1≠0) :
    neuronLoadMemoryStep memory pair 0=memory 0 := by
  simp only [neuronLoadMemoryStep,Ne.symm hd,Nat.reduceEqDiff,↓reduceIte]

theorem neuronLoadMemoryStep_high (memory : ℕ → ℕ) (pair : ℕ × ℕ) (i : ℕ)
    (hd : pair.1<32) (hi : 32 ≤ i) : neuronLoadMemoryStep memory pair i=memory i := by
  simp only [neuronLoadMemoryStep,show i≠pair.1 by omega,show i≠16 by omega,↓reduceIte]

theorem neuronLoadsMemory_outside (memory : ℕ → ℕ) (pairs : List (ℕ × ℕ)) (i : ℕ)
    (hi : i≠16) (hout : ∀ pair∈pairs, i≠pair.1) : neuronLoadsMemory memory pairs i=memory i := by
  induction pairs generalizing memory with
  | nil => rfl
  | cons pair pairs ih =>
    change neuronLoadsMemory (neuronLoadMemoryStep memory pair) pairs i=_
    rw [ih _ (by intro p hp; exact hout p (by simp [hp]))]
    simp only [neuronLoadMemoryStep,hout pair (by simp),hi,↓reduceIte]

/-- Distinct low call-port destinations receive the original actual metadata cells. -/
theorem neuronLoadsMemory_get (memory : ℕ → ℕ) (pairs : List (ℕ × ℕ))
    (hE : 32 ≤ memory 0) (hs : ∀ pair∈pairs, pair.1<32 ∧ pair.1≠0 ∧ pair.1≠16)
    (hu : pairs.Pairwise (fun a b => a.1≠b.1)) (pair : ℕ × ℕ) (hp : pair∈pairs) :
    neuronLoadsMemory memory pairs pair.1=memory (memory 0+pair.2) := by
  induction pairs generalizing memory with
  | nil => simp at hp
  | cons head pairs ih =>
    obtain ⟨hne,hu⟩ := List.pairwise_cons.mp hu
    obtain ⟨hhead,hhead0,hhead16⟩ := hs head (by simp)
    have hzero := neuronLoadMemoryStep_zero memory head hhead0
    rcases List.mem_cons.mp hp with he | hp
    · subst pair
      change neuronLoadsMemory (neuronLoadMemoryStep memory head) pairs head.1=_
      rw [neuronLoadsMemory_outside _ _ _ hhead16 (by intro p hp; exact hne p hp)]
      simp only [neuronLoadMemoryStep,↓reduceIte]
    · have he := ih (neuronLoadMemoryStep memory head) (by rw [hzero]; exact hE)
        (by intro p hp; exact hs p (by simp [hp])) hu hp
      rw [hzero] at he
      change neuronLoadsMemory (neuronLoadMemoryStep memory head) pairs pair.1=_
      rw [he]
      exact neuronLoadMemoryStep_high memory head _ hhead (by omega)

/-- Every restored call port is read from actual preserved metadata, not supplied as a computed value. -/
theorem machineSteps_neuronLoads (pre tail : Program) (o : Oracle) (s : MachineState)
    (pairs : List (ℕ × ℕ)) (pc cap : ℕ) (hlen : pre.length=pc) (hp : s.pc=pc)
    (hh : s.halted=false) (hE : 32 ≤ s.memory 0) (hpc : pc+3*pairs.length ≤ 1024)
    (hvalues : ∀ pair∈pairs, pair.1<32 ∧ pair.1≠0 ∧
      s.memory 0+pair.2 ≤ cap ∧ s.memory (s.memory 0+pair.2) ≤ cap) :
    ∃ result, machineSteps (pre++neuronLoadsProgram pairs++tail) o (3*pairs.length) s=some result ∧
      result.pc=pc+3*pairs.length ∧ result.halted=false ∧
      result.memory=neuronLoadsMemory s.memory pairs ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed ≤ s.elapsed+150*pairs.length*wordLength cap := by
  induction pairs generalizing s pre pc with
  | nil => exact ⟨s,by simp [neuronLoadsProgram,machineSteps],by simpa using hp,hh,rfl,rfl,rfl,rfl,rfl,rfl,by simp⟩
  | cons pair pairs ih =>
    obtain ⟨hdst,hne,haddr,hval⟩ := hvalues pair (by simp)
    obtain ⟨e,hr,hcost⟩ := machineSteps_neuronLoadMetadata_at pre (neuronLoadsProgram pairs++tail)
      o s pc pair.1 pair.2 hlen hp hh hE
    let r := {neuronLoadMetadataResult s pair.1 pair.2 with pc:=pc+3,elapsed:=e}
    have rm : r.memory=neuronLoadMemoryStep s.memory pair := rfl
    have rzero : r.memory 0=s.memory 0 := neuronLoadMemoryStep_zero s.memory pair hne
    have rhigh (i : ℕ) (hi : 32 ≤ i) : r.memory i=s.memory i := neuronLoadMemoryStep_high s.memory pair i hdst hi
    obtain ⟨result,hresult,hresultpc,hresulth,hresultmem,hi,ha,ho,hq,hhist,hresultcost⟩ :=
      ih (pre++neuronLoadMetadata pair.1 pair.2) r (pc+3)
        (by simp [hlen,neuronLoadMetadata]) rfl hh (by rw [rzero]; exact hE)
        (by simp only [List.length_cons] at hpc; omega)
        (by
          intro p hmem
          obtain ⟨hps,hpn,hpa,hpv⟩ := hvalues p (by simp [hmem])
          refine ⟨hps,hpn,?_,?_⟩
          · rw [rzero]; exact hpa
          · rw [rzero,rhigh _ (by omega)]; exact hpv)
    refine ⟨result,?_,?_,hresulth,?_,hi,ha,ho,hq,hhist,?_⟩
    · simp only [neuronLoadsProgram,List.flatMap_cons,List.length_cons,Nat.mul_succ,List.append_assoc] at hr hresult ⊢
      rw [show 3*pairs.length+3=3+3*pairs.length by omega,machineSteps_add,hr,Option.bind_some]
      exact hresult
    · simp only [List.length_cons]
      omega
    · rw [hresultmem,rm]
      rfl
    · have hw := wordLength_pos cap
      have hcap : 32 ≤ cap := by omega
      have hc := neuronLoadMetadataCost_le s pair.1 pair.2 cap (by omega) haddr hval
      have hpcW := wordLength_mono (show pc ≤ 1024 by simp only [List.length_cons] at hpc; omega)
      change wordLength pc ≤ 11 at hpcW
      change result.elapsed ≤ e+150*pairs.length*wordLength cap at hresultcost
      simp only [List.length_cons]
      nlinarith only [hc,hcost,hresultcost,hpcW,hw]

end Autoformalization.ReLUQuadrature
