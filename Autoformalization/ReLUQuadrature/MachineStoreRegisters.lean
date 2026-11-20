module

public import Autoformalization.ReLUQuadrature.MachineMemory
public import Autoformalization.ReLUQuadrature.MachineBlockExecution

/-! Actual fixed-register snapshots into contiguous heap metadata cells. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- The list names source registers, never source data. Pointer21 advances; one22 is a real control. -/
def storeRegistersBody (registers : List ℕ) : Program :=
  registers.flatMap fun r => [.store 21 r,.add 21 21 22]

theorem storeRegistersBody_length (rs : List ℕ) : (storeRegistersBody rs).length=2*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [storeRegistersBody,List.flatMap_cons] at *; omega

theorem relocate_storeRegistersBody (offset : ℕ) (rs : List ℕ) :
    relocateProgram offset (storeRegistersBody rs)=storeRegistersBody rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [storeRegistersBody,List.flatMap_cons,relocateProgram,List.map_append,List.map_cons,
      List.map_nil,Instruction.relocate] at *
    rw [ih]

def storeRegisterPairCost (s : MachineState) (r : ℕ) : ℕ :=
  29+wordLength r+2*wordLength (s.memory 21)+wordLength (s.memory r)
def storeRegisterPairResult (s : MachineState) (r : ℕ) : MachineState :=
  { (s.write (s.memory 21) (s.memory r)).write 21 (s.memory 21+1) with
    pc:=2,elapsed:=s.elapsed+storeRegisterPairCost s r }

theorem machineSteps_storeRegister_pair (tail : Program) (o : Oracle) (s : MachineState)
    (r : ℕ) (hp : s.pc=0) (hh : s.halted=false) (h22 : s.memory 22=1) (hb : 32≤s.memory 21) :
    machineSteps ([.store 21 r,.add 21 21 22]++tail) o 2 s=some (storeRegisterPairResult s r) := by
  simp [machineSteps,machineStep,hp,hh,storeRegisterPairResult,storeRegisterPairCost,MachineState.write,
    instructionCost,Instruction.immediates,wordLength,h22,show (21:ℕ)≠s.memory 21 by omega,
    show (22:ℕ)≠s.memory 21 by omega]
  omega

/-- The complete literal sequence snapshots actual register values; metadata contents are never prebuilt input. -/
theorem machineSteps_storeRegisters (tail : Program) (o : Oracle) (s : MachineState)
    (rs : List ℕ) (base cap : ℕ) (hp : s.pc=0) (hh : s.halted=false)
    (h21 : s.memory 21=base) (h22 : s.memory 22=1) (hb : 32≤base)
    (hend : base+rs.length≤cap)
    (hregs : ∀ r ∈ rs, r<32 ∧ r≠21) (hvals : ∀ r ∈ rs, s.memory r≤cap) :
    ∃ result,
      machineSteps (storeRegistersBody rs++tail) o (2*rs.length) s=some result ∧
      result.pc=2*rs.length ∧ result.halted=false ∧
      result.memory=(fun a => if a=21 then base+rs.length else
        storeWordsMemory s.memory base (rs.map s.memory) a) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed≤s.elapsed+100*rs.length^2*wordLength cap := by
  induction rs generalizing s base tail with
  | nil =>
    refine ⟨s,rfl,hp,hh,?_,rfl,rfl,rfl,rfl,rfl,by simp⟩
    funext a
    by_cases ha : a=21 <;> simp [storeWordsMemory,ha,h21]
  | cons r rs ih =>
    let pair := storeRegisterPairResult s r
    let localFrame := {pair with pc:=0,elapsed:=0}
    have hpair := machineSteps_storeRegister_pair (storeRegistersBody rs++tail) o s r hp hh h22 (by omega)
    have hlocal21 : localFrame.memory 21=base+1 := by simp [localFrame,pair,storeRegisterPairResult,MachineState.write,h21]
    have hlocal22 : localFrame.memory 22=1 := by
      simp [localFrame,pair,storeRegisterPairResult,MachineState.write,h21,h22,show (22:ℕ)≠base by omega]
    have hregval : ∀ a ∈ rs, localFrame.memory a=s.memory a := by
      intro a ha
      have hc := hregs a (by simp [ha])
      simp [localFrame,pair,storeRegisterPairResult,MachineState.write,h21,hc.2,show a≠base by omega]
    have hmap : rs.map localFrame.memory=rs.map s.memory := List.map_congr_left hregval
    obtain ⟨u,hu,hupc,huh,humem,hui,hua,huo,huq,huhist,hucost⟩ := ih [] localFrame (base+1)
      rfl hh hlocal21 hlocal22 (by omega) (by simp only [List.length_cons] at hend; omega)
      (by intro a ha; exact hregs a (by simp [ha]))
      (by intro a ha; rw [hregval a ha]; exact hvals a (by simp [ha]))
    simp only [List.append_nil] at hu
    obtain ⟨e,hrel,hrelcost⟩ := machineSteps_relocate [.store 21 r,.add 21 21 22]
      (storeRegistersBody rs) tail 2 rfl o (2*rs.length) localFrame u hu pair.elapsed
    have hentry : localFrame.relocate 2 pair.elapsed=pair := rfl
    rw [hentry,relocate_storeRegistersBody] at hrel
    refine ⟨u.relocate 2 e,?_,?_,huh,?_,hui,hua,huo,huq,huhist,?_⟩
    · rw [List.length_cons,show 2*(rs.length+1)=2+2*rs.length by omega,machineSteps_add]
      change (machineSteps ([.store 21 r,.add 21 21 22]++(storeRegistersBody rs++tail)) o 2 s).bind _=_
      rw [hpair,Option.bind_some]
      simpa only [storeRegistersBody,List.flatMap_cons,List.append_assoc] using hrel
    · change 2+u.pc=2*(rs.length+1)
      omega
    · change u.memory=_
      rw [humem,hmap]
      funext a
      by_cases ha : a=21
      · simp [ha]
        omega
      · simp only [ha,↓reduceIte,List.map_cons,storeWordsMemory]
        simp only [localFrame,pair,storeRegisterPairResult,MachineState.write,h21]
        change storeWordsMemory (fun i => if i=21 then base+1 else
          if i=base then s.memory r else s.memory i) (base+1) (rs.map s.memory) a=_
        rw [storeWordsMemory_update_outside _ (base+1) (rs.map s.memory) 21 (base+1) (Or.inl (by omega))]
        simp only [ha,↓reduceIte]
    · have hW := wordLength_pos cap
      have hr := hregs r (by simp)
      have hrw := wordLength_mono (show r≤31 by omega)
      rw [show wordLength 31=5 from rfl] at hrw
      have hbasew := wordLength_mono (show base≤cap by omega)
      have hvw := wordLength_mono (hvals r (by simp))
      have hpaircost : storeRegisterPairCost s r≤37*wordLength cap := by
        unfold storeRegisterPairCost
        rw [h21]
        omega
      change e+0≤pair.elapsed+u.elapsed+(2*rs.length)*(3*wordLength 2) at hrelcost
      change u.elapsed≤0+_ at hucost
      rw [show wordLength 2=2 from rfl] at hrelcost
      change e≤_
      change e+0≤s.elapsed+storeRegisterPairCost s r+u.elapsed+(2*rs.length)*(3*2) at hrelcost
      have hscale := Nat.mul_le_mul_left rs.length hW
      simp only [List.length_cons]
      nlinarith only [hrelcost,hucost,hpaircost,hscale,hW]

end Autoformalization.ReLUQuadrature
