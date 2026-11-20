module

public import Autoformalization.ReLUQuadrature.MachineAffineLayerSteps

/-! Relocated metadata blocks, with the larger affine-program addresses charged explicitly. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem relocate_affineLoads (pc : ℕ) (pairs : List (ℕ × ℕ)) :
    relocateProgram pc (neuronLoadsProgram pairs)=neuronLoadsProgram pairs := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    simp only [neuronLoadsProgram,List.flatMap_cons] at ih ⊢
    simp only [relocateProgram,List.map_append]
    rw [show List.map (Instruction.relocate pc) (neuronLoadMetadata pair.1 pair.2)=
      neuronLoadMetadata pair.1 pair.2 from rfl]
    exact congrArg (fun xs : Program => neuronLoadMetadata pair.1 pair.2++xs) ih

theorem relocate_affineStores (pc : ℕ) (pairs : List (ℕ × ℕ)) :
    relocateProgram pc (neuronStoresProgram pairs)=neuronStoresProgram pairs := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    simp only [neuronStoresProgram,List.flatMap_cons] at ih ⊢
    simp only [relocateProgram,List.map_append]
    rw [show List.map (Instruction.relocate pc) (neuronStoreMetadata pair.1 pair.2)=
      neuronStoreMetadata pair.1 pair.2 from rfl]
    exact congrArg (fun xs : Program => neuronStoreMetadata pair.1 pair.2++xs) ih

/-- A local proved metadata block executes at its actual larger program counter. -/
theorem machineSteps_affineLoads (pre tail : Program) (o : Oracle) (s : MachineState)
    (pairs : List (ℕ × ℕ)) (pc cap : ℕ) (hlen : pre.length=pc) (hp : s.pc=pc)
    (hh : s.halted=false) (hE : 32 ≤ s.memory 0) (hsize : 3*pairs.length ≤ 1024)
    (hpc : pc ≤ 2048)
    (hvalues : ∀ pair∈pairs, pair.1<32 ∧ pair.1≠0 ∧
      s.memory 0+pair.2 ≤ cap ∧ s.memory (s.memory 0+pair.2) ≤ cap) :
    ∃ result, machineSteps (pre++neuronLoadsProgram pairs++tail) o (3*pairs.length) s=some result ∧
      result.pc=pc+3*pairs.length ∧ result.halted=false ∧
      result.memory=neuronLoadsMemory s.memory pairs ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed ≤ s.elapsed+300*pairs.length*wordLength cap := by
  let localFrame := {s with pc:=0,elapsed:=0}
  obtain ⟨r,hr,rpc,rhh,rm,ri,ra,ro,rq,rhist,rcost⟩ :=
    machineSteps_neuronLoads [] [] o localFrame pairs 0 cap rfl rfl hh hE (by simpa only [Nat.zero_add] using hsize) hvalues
  simp only [List.nil_append,List.append_nil] at hr
  obtain ⟨elapsed,hrel,hcost⟩ := machineSteps_relocate pre (neuronLoadsProgram pairs) tail pc hlen
    o (3*pairs.length) localFrame r hr s.elapsed
  have he : localFrame.relocate pc s.elapsed=s := by
    change {s with pc:=pc}=s
    rw [← hp]
  rw [he,relocate_affineLoads] at hrel
  refine ⟨r.relocate pc elapsed,hrel,?_,rhh,rm,ri,ra,ro,rq,rhist,?_⟩
  · change pc+r.pc=pc+3*pairs.length
    simpa only [Nat.zero_add] using congrArg (pc+·) rpc
  · change r.elapsed ≤ 0+150*pairs.length*wordLength cap at rcost
    change elapsed+0 ≤ s.elapsed+r.elapsed+3*pairs.length*(3*wordLength pc) at hcost
    change elapsed ≤ _
    have hw := wordLength_pos cap
    have hpcW := wordLength_mono hpc
    change wordLength pc ≤ 12 at hpcW
    have scale := Nat.mul_le_mul_left pairs.length hw
    have rel := Nat.mul_le_mul_left (9*pairs.length) hpcW
    nlinarith only [rcost,hcost,scale,rel]

/-- A local proved metadata block executes at its actual larger program counter. -/
theorem machineSteps_affineStores (pre tail : Program) (o : Oracle) (s : MachineState)
    (pairs : List (ℕ × ℕ)) (pc cap : ℕ) (hlen : pre.length=pc) (hp : s.pc=pc)
    (hh : s.halted=false) (hE : 32 ≤ s.memory 0) (hsize : 3*pairs.length ≤ 1024)
    (hpc : pc ≤ 2048)
    (hvalues : ∀ pair∈pairs, pair.1<32 ∧ pair.1≠16 ∧
      s.memory 0+pair.2 ≤ cap ∧ s.memory pair.1 ≤ cap) :
    ∃ result, machineSteps (pre++neuronStoresProgram pairs++tail) o (3*pairs.length) s=some result ∧
      result.pc=pc+3*pairs.length ∧ result.halted=false ∧
      result.memory=neuronStoresMemory s.memory pairs ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed ≤ s.elapsed+300*pairs.length*wordLength cap := by
  let localFrame := {s with pc:=0,elapsed:=0}
  obtain ⟨r,hr,rpc,rhh,rm,ri,ra,ro,rq,rhist,rcost⟩ :=
    machineSteps_neuronStores [] [] o localFrame pairs 0 cap rfl rfl hh hE (by simpa only [Nat.zero_add] using hsize) hvalues
  simp only [List.nil_append,List.append_nil] at hr
  obtain ⟨elapsed,hrel,hcost⟩ := machineSteps_relocate pre (neuronStoresProgram pairs) tail pc hlen
    o (3*pairs.length) localFrame r hr s.elapsed
  have he : localFrame.relocate pc s.elapsed=s := by
    change {s with pc:=pc}=s
    rw [← hp]
  rw [he,relocate_affineStores] at hrel
  refine ⟨r.relocate pc elapsed,hrel,?_,rhh,rm,ri,ra,ro,rq,rhist,?_⟩
  · change pc+r.pc=pc+3*pairs.length
    simpa only [Nat.zero_add] using congrArg (pc+·) rpc
  · change r.elapsed ≤ 0+150*pairs.length*wordLength cap at rcost
    change elapsed+0 ≤ s.elapsed+r.elapsed+3*pairs.length*(3*wordLength pc) at hcost
    change elapsed ≤ _
    have hw := wordLength_pos cap
    have hpcW := wordLength_mono hpc
    change wordLength pc ≤ 12 at hpcW
    have scale := Nat.mul_le_mul_left pairs.length hw
    have rel := Nat.mul_le_mul_left (9*pairs.length) hpcW
    nlinarith only [rcost,hcost,scale,rel]

theorem affineLayerDimensionSaves_valid :
    ∀ p∈affineLayerDimensionSaves, p.1<32 ∧ p.1≠16 := by decide
theorem affineLayerDimensionSaves_distinct :
    affineLayerDimensionSaves.Pairwise (fun a b => a.2≠b.2) := by decide
theorem affineLayerTermLoads_valid :
    ∀ p∈affineLayerTermLoads, p.1<32 ∧ p.1≠0 ∧ p.1≠16 := by decide
theorem affineLayerTermLoads_distinct :
    affineLayerTermLoads.Pairwise (fun a b => a.1≠b.1) := by decide
theorem affineLayerRestoreLoads_valid :
    ∀ p∈affineLayerRestoreLoads, p.1<32 ∧ p.1≠0 ∧ p.1≠16 := by decide
theorem affineLayerRestoreLoads_distinct :
    affineLayerRestoreLoads.Pairwise (fun a b => a.1≠b.1) := by decide

/-- The caller's three scratch ports are initialized by real instructions after metadata loads. -/
theorem machineSteps_affineLayer_termSetup (pre tail : Program) (o : Oracle) (s : MachineState)
    (cap : ℕ) (hlen : pre.length=58) (hp : s.pc=58) (hh : s.halted=false) (hE : 32 ≤ s.memory 0)
    (hvalues : ∀ pair∈affineLayerTermLoads,
      s.memory 0+pair.2 ≤ cap ∧ s.memory (s.memory 0+pair.2) ≤ cap) :
    ∃ result, machineSteps (pre++affineLayerTermSetup++tail) o 18 s=some result ∧
      result.pc=76 ∧ result.halted=false ∧
      result.memory=(fun i => if i=3 then 0 else if i=2 then 0 else if i=1 then 0 else
        neuronLoadsMemory s.memory affineLayerTermLoads i) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed ≤ s.elapsed+1600*wordLength cap := by
  obtain ⟨r,hr,rpc,rhh,rm,ri,ra,ro,rq,rhist,rcost⟩ := machineSteps_affineLoads
    pre (affineLayerZeroPorts++tail) o s affineLayerTermLoads 58 cap hlen hp hh hE (by decide) (by decide)
    (by intro pair hp; obtain ⟨hlo,hzero,h16⟩ := affineLayerTermLoads_valid pair hp
        exact ⟨hlo,hzero,hvalues pair hp⟩)
  rw [show 3*affineLayerTermLoads.length=15 from rfl] at hr
  have rpc' : r.pc=73 := rpc
  have hz := machineSteps_affineLayer_zeroPorts (pre++neuronLoadsProgram affineLayerTermLoads) tail o r
    (by rw [List.length_append,hlen,neuronLoadsProgram_length]; rfl) rpc' rhh
  refine ⟨affineLayerZeroPortsResult r,?_,rfl,rhh,?_,ri,ra,ro,rq,rhist,?_⟩
  · change machineSteps (pre++affineLayerTermSetup++tail) o (15+3) s=_
    rw [machineSteps_add]
    have hr' : machineSteps (pre++affineLayerTermSetup++tail) o 15 s=some r := by
      simpa only [affineLayerTermSetup,List.append_assoc] using hr
    rw [hr',Option.bind_some]
    simpa only [affineLayerTermSetup,List.append_assoc] using hz
  · simp only [affineLayerZeroPortsResult,MachineState.write,rm]
  · change r.elapsed+56 ≤ _
    change r.elapsed ≤ s.elapsed+1500*wordLength cap at rcost
    have hw := wordLength_pos cap
    omega

/-- All eight public exit ports are loaded from the layer's persistent metadata. -/
theorem machineSteps_affineLayer_restore (pre tail : Program) (o : Oracle) (s : MachineState)
    (cap : ℕ) (hlen : pre.length=1121) (hp : s.pc=1121) (hh : s.halted=false) (hE : 32 ≤ s.memory 0)
    (hvalues : ∀ pair∈affineLayerRestoreLoads,
      s.memory 0+pair.2 ≤ cap ∧ s.memory (s.memory 0+pair.2) ≤ cap) :
    ∃ result, machineSteps (pre++affineLayerRestore++tail) o 24 s=some result ∧
      result.pc=1145 ∧ result.halted=false ∧
      result.memory=neuronLoadsMemory s.memory affineLayerRestoreLoads ∧
      (∀ pair∈affineLayerRestoreLoads, result.memory pair.1=s.memory (s.memory 0+pair.2)) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed ≤ s.elapsed+2400*wordLength cap := by
  obtain ⟨r,hr,rpc,rhh,rm,ri,ra,ro,rq,rhist,rcost⟩ := machineSteps_affineLoads
    pre tail o s affineLayerRestoreLoads 1121 cap hlen hp hh hE (by decide) (by decide)
    (by intro pair hp; obtain ⟨hlo,hzero,h16⟩ := affineLayerRestoreLoads_valid pair hp
        exact ⟨hlo,hzero,hvalues pair hp⟩)
  refine ⟨r,hr,rpc,rhh,rm,?_,ri,ra,ro,rq,rhist,rcost⟩
  intro pair hp
  rw [rm]
  exact neuronLoadsMemory_get s.memory affineLayerRestoreLoads hE affineLayerRestoreLoads_valid
    affineLayerRestoreLoads_distinct pair hp

theorem affineLayerSumLoads_valid :
    ∀ p∈affineLayerSumLoads, p.1<32 ∧ p.1≠0 ∧ p.1≠16 := by decide
theorem affineLayerSumLoads_distinct :
    affineLayerSumLoads.Pairwise (fun a b => a.1≠b.1) := by decide

/-- The term count is read and incremented, then the sum's actual tables/destination are loaded. -/
theorem machineSteps_affineLayer_sumSetup (pre tail : Program) (o : Oracle) (s : MachineState)
    (cap : ℕ) (hlen : pre.length=823) (hp : s.pc=823) (hh : s.halted=false) (hE : 32 ≤ s.memory 0)
    (hcountAddr : s.memory 0+33 ≤ cap) (hcount : s.memory (s.memory 0+33)+1 ≤ cap)
    (hvalues : ∀ pair∈affineLayerSumLoads,
      s.memory 0+pair.2 ≤ cap ∧ s.memory (s.memory 0+pair.2) ≤ cap) :
    ∃ result, machineSteps (pre++affineLayerSumSetup++tail) o 17 s=some result ∧
      result.pc=840 ∧ result.halted=false ∧
      result.memory=neuronLoadsMemory
        (affineLayerSumIncrementResult (neuronLoadMetadataResult s 18 33)).memory affineLayerSumLoads ∧
      result.memory 18=s.memory (s.memory 0+33)+1 ∧
      (∀ pair∈affineLayerSumLoads, result.memory pair.1=s.memory (s.memory 0+pair.2)) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed ≤ s.elapsed+1500*wordLength cap := by
  obtain ⟨le,hl,lcost⟩ := machineSteps_neuronLoadMetadata_at pre
    (affineLayerSumIncrement++neuronLoadsProgram affineLayerSumLoads++tail) o s 823 18 33 hlen hp hh hE
  let loaded := {neuronLoadMetadataResult s 18 33 with pc:=826,elapsed:=le}
  have l18 : loaded.memory 18=s.memory (s.memory 0+33) := rfl
  let inc := affineLayerSumIncrementResult loaded
  have inc0 : inc.memory 0=s.memory 0 := rfl
  have inc18 : inc.memory 18=s.memory (s.memory 0+33)+1 := rfl
  have incHigh (a : ℕ) (ha : 32 ≤ a) : inc.memory a=s.memory a := by
    simp only [inc,affineLayerSumIncrementResult,loaded,neuronLoadMetadataResult,MachineState.write,
      show a≠18 by omega,show a≠22 by omega,show a≠16 by omega,↓reduceIte]
  have hi := machineSteps_affineLayer_sumIncrement (pre++neuronLoadMetadata 18 33)
    (neuronLoadsProgram affineLayerSumLoads++tail) o loaded
    (by simp [hlen,neuronLoadMetadata]) rfl hh
  obtain ⟨r,hr,rpc,rhh,rm,ri,ra,ro,rq,rhist,rcost⟩ := machineSteps_affineLoads
    (pre++neuronLoadMetadata 18 33++affineLayerSumIncrement) tail o inc affineLayerSumLoads 828 cap
    (by simp [hlen,neuronLoadMetadata,affineLayerSumIncrement]) rfl hh (by rw [inc0]; exact hE)
    (by decide) (by decide)
    (by
      intro pair hp
      obtain ⟨hlo,hzero,h16⟩ := affineLayerSumLoads_valid pair hp
      refine ⟨hlo,hzero,?_,?_⟩
      · rw [inc0]; exact (hvalues pair hp).1
      · rw [inc0,incHigh _ (by omega)]; exact (hvalues pair hp).2)
  refine ⟨r,?_,rpc,rhh,rm,?_,?_,ri,ra,ro,rq,rhist,?_⟩
  · have hl' : machineSteps (pre++affineLayerSumSetup++tail) o 3 s=some loaded := by
      simpa only [affineLayerSumSetup,List.append_assoc] using hl
    have hi' : machineSteps (pre++affineLayerSumSetup++tail) o 2 loaded=some inc := by
      simpa only [affineLayerSumSetup,List.append_assoc] using hi
    have hr' : machineSteps (pre++affineLayerSumSetup++tail) o 12 inc=some r := by
      rw [show 3*affineLayerSumLoads.length=12 from rfl] at hr
      simpa only [affineLayerSumSetup,List.append_assoc] using hr
    rw [show 17=3+(2+12) from rfl,machineSteps_add,hl',Option.bind_some,
      machineSteps_add,hi',Option.bind_some]
    exact hr'
  · rw [rm,neuronLoadsMemory_outside _ _ _ (by decide) (by decide)]
    exact inc18
  · intro pair hp
    rw [rm,neuronLoadsMemory_get _ _ (by rw [inc0]; exact hE)
      affineLayerSumLoads_valid affineLayerSumLoads_distinct pair hp,inc0,incHigh _ (by omega)]
  · have lc := neuronLoadMetadataCost_le s 18 33 cap (by omega) hcountAddr (by omega)
    rw [show wordLength 823=10 from rfl] at lcost
    change r.elapsed ≤ inc.elapsed+1200*wordLength cap at rcost
    change r.elapsed ≤ _
    have incCost : inc.elapsed=le+66+wordLength (s.memory (s.memory 0+33)) := rfl
    rw [incCost] at rcost
    have wc := wordLength_mono (show s.memory (s.memory 0+33) ≤ cap by omega)
    have w := wordLength_pos cap
    omega

end Autoformalization.ReLUQuadrature
