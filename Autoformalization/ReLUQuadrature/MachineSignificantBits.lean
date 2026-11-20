module

public import Autoformalization.ReLUQuadrature.MachineMemory
public import Autoformalization.ReLUQuadrature.MachineLoops
public import Autoformalization.ReLUQuadrature.LittleEndianBits

/-! Actual forward RAM scan computing the canonical payload length of a padded bit array. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Remaining4, pointer5, position6, last-true length7, one8, loaded bit9. -/
def significantBitsPrefix : Program :=
  [.literal 6 0,.literal 7 0,.literal 8 1,
   .branchZero 4 11,.load 9 5,.add 6 6 8,.branchZero 9 8,.copy 7 6,
   .add 5 5 8,.sub 4 4 8,.jump 3]

def significantBitsState (frame : MachineState) (pc remaining pointer position last bit elapsed : ℕ) : MachineState :=
  { frame with
    pc := pc
    memory := fun a => if a=4 then remaining else if a=5 then pointer else if a=6 then position else
      if a=7 then last else if a=8 then 1 else if a=9 then bit else frame.memory a
    elapsed := elapsed
    halted := false }

def significantBitsEntry (frame : MachineState) (count base : ℕ) : MachineState :=
  { (frame.write 4 count).write 5 base with pc:=0,halted:=false }

theorem machineSteps_significantBits_init (tail : Program) (oracle : Oracle) (frame : MachineState)
    (count base : ℕ) :
    machineSteps (significantBitsPrefix++tail) oracle 3 (significantBitsEntry frame count base)=
      some (significantBitsState frame 3 count base 0 0 (frame.memory 9) (frame.elapsed+28)) := by
  simp [machineSteps,machineStep,significantBitsPrefix,significantBitsEntry,significantBitsState,
    MachineState.write,instructionCost,Instruction.immediates,wordLength]
  funext a
  by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
    by_cases h7 : a=7 <;> by_cases h8 : a=8 <;> by_cases h9 : a=9 <;> simp_all

/-- The loop test, real bit load, position increment and Boolean branch. -/
theorem machineSteps_significantBits_read (tail : Program) (oracle : Oracle) (frame : MachineState)
    (remaining pointer position last oldBit elapsed : ℕ) (bit : Bool)
    (hp : 32 ≤ pointer) (hbit : frame.memory pointer=bit.toNat) :
    machineSteps (significantBitsPrefix++tail) oracle 4
      (significantBitsState frame 3 (remaining+1) pointer position last oldBit elapsed)=
      some (significantBitsState frame (if bit then 7 else 8) (remaining+1) pointer (position+1) last
        bit.toNat (elapsed+65+wordLength (remaining+1)+wordLength pointer+wordLength position)) := by
  cases bit <;>
    simp [machineSteps,machineStep,significantBitsPrefix,significantBitsState,MachineState.write,
      instructionCost,Instruction.immediates,wordLength,hbit,
      show pointer ≠ 4 by omega,show pointer ≠ 5 by omega,show pointer ≠ 6 by omega,
      show pointer ≠ 7 by omega,show pointer ≠ 8 by omega,show pointer ≠ 9 by omega]
  all_goals constructor
  all_goals first
    | (funext a
       by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
         by_cases h7 : a=7 <;> by_cases h8 : a=8 <;> by_cases h9 : a=9 <;> simp_all)
    | omega

theorem machineSteps_significantBits_copy (tail : Program) (oracle : Oracle) (frame : MachineState)
    (remaining pointer position last elapsed : ℕ) :
    machineSteps (significantBitsPrefix++tail) oracle 1
      (significantBitsState frame 7 remaining pointer position last 1 elapsed)=
      some (significantBitsState frame 8 remaining pointer position position 1
        (elapsed+15+wordLength position)) := by
  simp [machineSteps,machineStep,significantBitsPrefix,significantBitsState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext a
    by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
      by_cases h7 : a=7 <;> by_cases h8 : a=8 <;> by_cases h9 : a=9 <;> simp_all
  · omega

theorem machineSteps_significantBits_advance (tail : Program) (oracle : Oracle) (frame : MachineState)
    (remaining pointer position last bit elapsed : ℕ) :
    machineSteps (significantBitsPrefix++tail) oracle 3
      (significantBitsState frame 8 (remaining+1) pointer position last bit elapsed)=
      some (significantBitsState frame 3 remaining (pointer+1) position last bit
        (elapsed+54+wordLength pointer+wordLength (remaining+1))) := by
  simp [machineSteps,machineStep,significantBitsPrefix,significantBitsState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext a
    by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
      by_cases h7 : a=7 <;> by_cases h8 : a=8 <;> by_cases h9 : a=9 <;> simp_all
  · omega

theorem machineSteps_significantBits_zero (tail : Program) (oracle : Oracle) (frame : MachineState)
    (pointer position last bit elapsed : ℕ) :
    machineSteps (significantBitsPrefix++tail) oracle 1
      (significantBitsState frame 3 0 pointer position last bit elapsed)=
      some (significantBitsState frame 11 0 pointer position last bit (elapsed+15)) := by
  simp [machineSteps,machineStep,significantBitsPrefix,significantBitsState,
    instructionCost,Instruction.immediates,wordLength]

def significantBitsOneCost (remaining pointer position : ℕ) (bit : Bool) : ℕ :=
  119+2*wordLength remaining+2*wordLength pointer+wordLength position+
    if bit then 15+wordLength (position+1) else 0

/-- One complete real scan iteration, with the conditional last-index copy charged. -/
theorem machineSteps_significantBits_one (tail : Program) (oracle : Oracle) (frame : MachineState)
    (remaining pointer position last oldBit elapsed : ℕ) (bit : Bool)
    (hp : 32 ≤ pointer) (hbit : frame.memory pointer=bit.toNat) :
    machineSteps (significantBitsPrefix++tail) oracle (7+bit.toNat)
      (significantBitsState frame 3 (remaining+1) pointer position last oldBit elapsed)=
      some (significantBitsState frame 3 remaining (pointer+1) (position+1)
        (if bit then position+1 else last) bit.toNat
        (elapsed+significantBitsOneCost (remaining+1) pointer position bit)) := by
  cases bit with
  | false =>
    rw [show 7+Bool.toNat false=4+3 from rfl,machineSteps_add,
      machineSteps_significantBits_read _ _ _ _ _ _ _ _ _ false hp hbit,Option.bind_some]
    simp only [Bool.false_eq_true,ite_false]
    rw [machineSteps_significantBits_advance]
    congr 2
    simp only [significantBitsOneCost,Bool.false_eq_true,ite_false]
    omega
  | true =>
    rw [show 7+Bool.toNat true=4+(1+3) from rfl,machineSteps_add,
      machineSteps_significantBits_read _ _ _ _ _ _ _ _ _ true hp hbit,Option.bind_some]
    simp only [ite_true,Bool.toNat_true]
    rw [machineSteps_add,machineSteps_significantBits_copy,Option.bind_some,
      machineSteps_significantBits_advance]
    congr 2
    simp only [significantBitsOneCost,ite_true]
    omega

theorem significantBitsOneCost_le (remaining pointer position N : ℕ) (bit : Bool)
    (hr : remaining ≤ N) (hp : pointer ≤ N) (hpos : position+1 ≤ N) :
    significantBitsOneCost remaining pointer position bit ≤ 200*wordLength N := by
  have h1 := wordLength_mono hr
  have h2 := wordLength_mono hp
  have h3 := wordLength_mono (show position ≤ N by omega)
  have h4 := wordLength_mono hpos
  have h5 := wordLength_pos N
  cases bit <;> simp only [significantBitsOneCost,Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- The actual finite scan leaves all RAM unchanged and computes the literal forward-scan result. -/
theorem machineSteps_significantBits_loop (tail : Program) (oracle : Oracle) (frame : MachineState)
    (bits : List Bool) (pointer position last oldBit elapsed N : ℕ)
    (hp : 32 ≤ pointer) (hcap : pointer+bits.length ≤ N) (hpos : position+bits.length ≤ N)
    (hmem : ∀ i : Fin bits.length, frame.memory (pointer+i.val)=bits[i.val].toNat) :
    ∃ steps e bit,
      steps ≤ 8*bits.length+1 ∧
      machineSteps (significantBitsPrefix++tail) oracle steps
        (significantBitsState frame 3 bits.length pointer position last oldBit elapsed)=
        some (significantBitsState frame 11 0 (pointer+bits.length) (position+bits.length)
          (scanSignificantBits bits position last) bit e) ∧
      e ≤ elapsed+200*bits.length*wordLength N+15 := by
  induction bits generalizing pointer position last oldBit elapsed with
  | nil =>
    refine ⟨1,elapsed+15,oldBit,by simp,?_,by simp⟩
    simpa [scanSignificantBits] using machineSteps_significantBits_zero tail oracle frame pointer position last oldBit elapsed
  | cons bit bits ih =>
    have hb : frame.memory pointer=bit.toNat := by simpa using hmem ⟨0,by simp⟩
    have ht : ∀ i : Fin bits.length, frame.memory (pointer+1+i.val)=bits[i.val].toNat := by
      intro i
      have h := hmem ⟨i.val+1,by simp only [List.length_cons]; omega⟩
      simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
    let eHead := elapsed+significantBitsOneCost (bits.length+1) pointer position bit
    obtain ⟨steps,e,lastBit,hsteps,hrun,hcost⟩ := ih (pointer+1) (position+1)
      (if bit then position+1 else last) bit.toNat eHead (by omega)
      (by simp only [List.length_cons] at hcap; omega)
      (by simp only [List.length_cons] at hpos; omega) ht
    refine ⟨7+bit.toNat+steps,e,lastBit,?_,?_,?_⟩
    · have hbit : bit.toNat ≤ 1 := by cases bit <;> decide
      simp only [List.length_cons]
      omega
    · rw [machineSteps_add,List.length_cons,machineSteps_significantBits_one _ _ _ _ _ _ _ _ _ bit hp hb,
        Option.bind_some]
      simpa only [scanSignificantBits,List.length_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hrun
    · have hc := significantBitsOneCost_le (bits.length+1) pointer position N bit
        (by simp only [List.length_cons] at hcap; omega)
        (by simp only [List.length_cons] at hcap; omega)
        (by simp only [List.length_cons] at hpos; omega)
      dsimp only [eHead] at hcost
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_mul]
      omega

/-- Initialize both scan indices and compute the exact canonical payload length by real RAM reads. -/
theorem machineSteps_significantBits (tail : Program) (oracle : Oracle) (frame : MachineState)
    (bits : List Bool) (base N : ℕ) (hp : 32 ≤ base) (hcap : base+bits.length ≤ N)
    (hmem : ∀ i : Fin bits.length, frame.memory (base+i.val)=bits[i.val].toNat) :
    ∃ steps e bit,
      steps ≤ 8*bits.length+4 ∧
      machineSteps (significantBitsPrefix++tail) oracle steps (significantBitsEntry frame bits.length base)=
        some (significantBitsState frame 11 0 (base+bits.length) bits.length
          (lowBitsValue bits).bits.length bit e) ∧
      e ≤ frame.elapsed+300*(bits.length+1)*wordLength N := by
  obtain ⟨steps,e,bit,hsteps,hrun,hcost⟩ := machineSteps_significantBits_loop tail oracle frame bits
    base 0 0 (frame.memory 9) (frame.elapsed+28) N hp hcap (by omega) hmem
  simp only [Nat.zero_add,scanSignificantBits_zero] at hrun
  refine ⟨3+steps,e,bit,by omega,?_,?_⟩
  · rw [machineSteps_add,machineSteps_significantBits_init,Option.bind_some,hrun]
  · have hw := wordLength_pos N
    nlinarith only [hcost,hw]

/-- Prepared count/pointer controls are used literally, without an uncharged loader. -/
theorem significantBitsEntry_eq_self (frame : MachineState) (hpc : frame.pc=0) (hh : frame.halted=false) :
    significantBitsEntry frame (frame.memory 4) (frame.memory 5)=frame := by
  cases frame
  simp_all [significantBitsEntry,MachineState.write]
  funext a
  by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> simp_all

/-- Complete real scan with all input RAM and streams unchanged outside its six control cells. -/
theorem machineSteps_significantBits_spec (tail : Program) (oracle : Oracle) (frame : MachineState)
    (bits : List Bool) (base N : ℕ) (hp : 32 ≤ base) (hcap : base+bits.length ≤ N)
    (hmem : ∀ i : Fin bits.length, frame.memory (base+i.val)=bits[i.val].toNat) :
    ∃ steps result,
      steps ≤ 8*bits.length+4 ∧
      machineSteps (significantBitsPrefix++tail) oracle steps (significantBitsEntry frame bits.length base)=some result ∧
      result.pc=11 ∧ result.halted=false ∧ result.memory 4=0 ∧ result.memory 5=base+bits.length ∧
      result.memory 6=bits.length ∧ result.memory 7=(lowBitsValue bits).bits.length ∧ result.memory 8=1 ∧
      result.input=frame.input ∧ result.answer=frame.answer ∧ result.outputRev=frame.outputRev ∧
      result.queryRev=frame.queryRev ∧ result.queriesRev=frame.queriesRev ∧
      (∀ a, a<4 ∨ 9<a → result.memory a=frame.memory a) ∧
      result.elapsed ≤ frame.elapsed+300*(bits.length+1)*wordLength N := by
  obtain ⟨steps,e,bit,hsteps,hrun,hcost⟩ := machineSteps_significantBits tail oracle frame bits base N hp hcap hmem
  refine ⟨steps,_,hsteps,hrun,?_⟩
  simp [significantBitsState]
  constructor
  · intro a ha
    simp [show a ≠ 4 by omega,show a ≠ 5 by omega,show a ≠ 6 by omega,
      show a ≠ 7 by omega,show a ≠ 8 by omega,show a ≠ 9 by omega]
  · exact hcost

end Autoformalization.ReLUQuadrature
