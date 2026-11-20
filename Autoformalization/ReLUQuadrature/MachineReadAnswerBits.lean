module

public import Autoformalization.ReLUQuadrature.MachineMemory
public import Autoformalization.ReLUQuadrature.MachineLoops
public import Autoformalization.ReLUQuadrature.EncodingSize

/-! Read a canonical oracle answer into little-endian bit cells using small counters. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Count the unary length, then store that many answer bits; there is no large-word shift. -/
def readAnswerBitsPrefix : Program :=
  [.literal 7 1, .literal 4 0,
   .readAnswer 6 13, .branchZero 6 6, .add 4 4 7, .jump 2,
   .copy 8 4,
   .branchZero 8 13, .readAnswer 6 13, .store 5 6, .add 5 5 7, .sub 8 8 7, .jump 7]

def answerBitsState (frame : MachineState) (pc total pointer remaining bit elapsed : ℕ)
    (answer : List Bool) : MachineState :=
  { frame with
    pc := pc
    memory := fun a => if a=4 then total else if a=5 then pointer else if a=6 then bit else
      if a=7 then 1 else if a=8 then remaining else frame.memory a
    answer := answer
    elapsed := elapsed
    halted := false }

def answerBitsEntry (frame : MachineState) (base : ℕ) : MachineState :=
  { frame.write 5 base with pc := 0, halted := false }

theorem machineSteps_answerBits_init (tail : Program) (oracle : Oracle) (frame : MachineState)
    (base : ℕ) :
    machineSteps (readAnswerBitsPrefix++tail) oracle 2 (answerBitsEntry frame base) =
      some (answerBitsState frame 2 0 base (frame.memory 8) (frame.memory 6)
        (frame.elapsed+17) frame.answer) := by
  simp [machineSteps,machineStep,readAnswerBitsPrefix,answerBitsEntry,answerBitsState,
    MachineState.write,instructionCost,Instruction.immediates,wordLength]
  funext a
  by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
    by_cases h7 : a=7 <;> by_cases h8 : a=8 <;> simp_all

theorem machineSteps_answerBits_unary_step (tail : Program) (oracle : Oracle) (frame : MachineState)
    (total pointer remaining bit elapsed : ℕ) (rest : List Bool) :
    machineSteps (readAnswerBitsPrefix++tail) oracle 4
      (answerBitsState frame 2 total pointer remaining bit elapsed (true::rest)) =
      some (answerBitsState frame 2 (total+1) pointer remaining 1
        (elapsed+55+wordLength total) rest) := by
  simp [machineSteps,machineStep,readAnswerBitsPrefix,answerBitsState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext a
    by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
      by_cases h7 : a=7 <;> by_cases h8 : a=8 <;> simp_all
  · omega

theorem machineSteps_answerBits_unary_exit (tail : Program) (oracle : Oracle) (frame : MachineState)
    (total pointer remaining bit elapsed : ℕ) (rest : List Bool) :
    machineSteps (readAnswerBitsPrefix++tail) oracle 2
      (answerBitsState frame 2 total pointer remaining bit elapsed (false::rest)) =
      some (answerBitsState frame 6 total pointer remaining 0 (elapsed+27) rest) := by
  simp [machineSteps,machineStep,readAnswerBitsPrefix,answerBitsState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  funext a
  by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
    by_cases h7 : a=7 <;> by_cases h8 : a=8 <;> simp_all

/-- The length prefix is consumed by actual single-bit reads, with bounded counter-word costs. -/
theorem machineSteps_answerBits_unary (tail : Program) (oracle : Oracle) (frame : MachineState)
    (len total pointer remaining bit elapsed N : ℕ) (hcap : total+len ≤ N) (rest : List Bool) :
    ∃ finalElapsed,
      machineSteps (readAnswerBitsPrefix++tail) oracle (4*len+2)
        (answerBitsState frame 2 total pointer remaining bit elapsed
          (List.replicate len true ++ false::rest)) =
        some (answerBitsState frame 6 (total+len) pointer remaining 0 finalElapsed rest) ∧
      finalElapsed ≤ elapsed+(55+wordLength N)*len+27 := by
  induction len generalizing total bit elapsed with
  | zero =>
    refine ⟨elapsed+27,?_,by simp⟩
    simpa using machineSteps_answerBits_unary_exit tail oracle frame total pointer remaining bit elapsed rest
  | succ len ih =>
    obtain ⟨e,he,hcost⟩ := ih (total+1) 1 (elapsed+55+wordLength total) (by omega)
    refine ⟨e,?_,?_⟩
    · rw [show 4*(len+1)+2=4+(4*len+2) by omega,machineSteps_add]
      simp only [List.replicate_succ,List.cons_append]
      rw [machineSteps_answerBits_unary_step,Option.bind_some]
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using he
    · have hw := wordLength_mono (show total ≤ N by omega)
      nlinarith only [hcost,hw]

theorem machineSteps_answerBits_payload_prepare (tail : Program) (oracle : Oracle)
    (frame : MachineState) (total pointer remaining elapsed : ℕ) (rest : List Bool) :
    machineSteps (readAnswerBitsPrefix++tail) oracle 1
      (answerBitsState frame 6 total pointer remaining 0 elapsed rest) =
      some (answerBitsState frame 7 total pointer total 0 (elapsed+15+wordLength total) rest) := by
  simp [machineSteps,machineStep,readAnswerBitsPrefix,answerBitsState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext a
    by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
      by_cases h7 : a=7 <;> by_cases h8 : a=8 <;> simp_all
  · omega

/-- Actual loop test, bit read, and store into the current heap cell. -/
theorem machineSteps_answerBits_payload_store (tail : Program) (oracle : Oracle)
    (frame : MachineState) (total pointer remaining oldBit elapsed : ℕ) (hp : 32 ≤ pointer)
    (bit : Bool) (rest : List Bool) :
    machineSteps (readAnswerBitsPrefix++tail) oracle 3
      (answerBitsState frame 7 total pointer (remaining+1) oldBit elapsed (bit::rest)) =
      some (answerBitsState (frame.write pointer bit.toNat) 10 total pointer (remaining+1) bit.toNat
        (elapsed+50+wordLength (remaining+1)+wordLength pointer) rest) := by
  cases bit <;>
    simp [machineSteps,machineStep,readAnswerBitsPrefix,answerBitsState,MachineState.write,
      instructionCost,Instruction.immediates,wordLength]
  all_goals constructor
  all_goals first
    | (funext a
       by_cases hptr : a=pointer
       · subst a
         simp [show pointer ≠ 4 by omega, show pointer ≠ 5 by omega,
           show pointer ≠ 6 by omega, show pointer ≠ 7 by omega, show pointer ≠ 8 by omega]
       · by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
           by_cases h7 : a=7 <;> by_cases h8 : a=8 <;> simp_all)
    | omega

theorem machineSteps_answerBits_payload_advance (tail : Program) (oracle : Oracle)
    (frame : MachineState) (total pointer remaining bit elapsed : ℕ) (rest : List Bool) :
    machineSteps (readAnswerBitsPrefix++tail) oracle 3
      (answerBitsState frame 10 total pointer (remaining+1) bit elapsed rest) =
      some (answerBitsState frame 7 total (pointer+1) remaining bit
        (elapsed+55+wordLength pointer+wordLength (remaining+1)) rest) := by
  simp [machineSteps,machineStep,readAnswerBitsPrefix,answerBitsState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]
  constructor
  · funext a
    by_cases h4 : a=4 <;> by_cases h5 : a=5 <;> by_cases h6 : a=6 <;>
      by_cases h7 : a=7 <;> by_cases h8 : a=8 <;> simp_all
  · omega

theorem machineSteps_answerBits_payload_exit (tail : Program) (oracle : Oracle)
    (frame : MachineState) (total pointer bit elapsed : ℕ) (rest : List Bool) :
    machineSteps (readAnswerBitsPrefix++tail) oracle 1
      (answerBitsState frame 7 total pointer 0 bit elapsed rest) =
      some (answerBitsState frame 13 total pointer 0 bit (elapsed+18) rest) := by
  simp [machineSteps,machineStep,readAnswerBitsPrefix,answerBitsState,MachineState.write,
    instructionCost,Instruction.immediates,wordLength]

/-- One complete payload iteration, storing the bit and advancing both bounded counters. -/
theorem machineSteps_answerBits_payload_step (tail : Program) (oracle : Oracle)
    (frame : MachineState) (total pointer remaining oldBit elapsed : ℕ) (hp : 32 ≤ pointer)
    (bit : Bool) (rest : List Bool) :
    machineSteps (readAnswerBitsPrefix++tail) oracle 6
      (answerBitsState frame 7 total pointer (remaining+1) oldBit elapsed (bit::rest)) =
      some (answerBitsState (frame.write pointer bit.toNat) 7 total (pointer+1) remaining bit.toNat
        (elapsed+105+2*wordLength (remaining+1)+2*wordLength pointer) rest) := by
  rw [show 6=3+3 from rfl,machineSteps_add,machineSteps_answerBits_payload_store _ _ _ _ _ _ _ _ hp,
    Option.bind_some,machineSteps_answerBits_payload_advance]
  congr 2
  omega

def answerBitsStoredFrame (frame : MachineState) (pointer : ℕ) (bits : List Bool) : MachineState :=
  { frame with memory := storeWordsMemory frame.memory pointer (bits.map Bool.toNat) }

/-- Actual finite bit-array storage, with no arithmetic on the represented large natural. -/
theorem machineSteps_answerBits_payload (tail : Program) (oracle : Oracle)
    (bits : List Bool) (frame : MachineState) (total pointer oldBit elapsed N : ℕ)
    (hp : 32 ≤ pointer) (hcap : pointer+bits.length ≤ N) (rest : List Bool) :
    ∃ finalElapsed lastBit,
      machineSteps (readAnswerBitsPrefix++tail) oracle (6*bits.length+1)
        (answerBitsState frame 7 total pointer bits.length oldBit elapsed (bits++rest)) =
        some (answerBitsState (answerBitsStoredFrame frame pointer bits) 13 total
          (pointer+bits.length) 0 lastBit finalElapsed rest) ∧
      finalElapsed ≤ elapsed+(105+4*wordLength N)*bits.length+18 := by
  induction bits generalizing frame pointer oldBit elapsed with
  | nil =>
    refine ⟨elapsed+18,oldBit,?_,by simp⟩
    simpa [answerBitsStoredFrame,storeWordsMemory] using
      machineSteps_answerBits_payload_exit tail oracle frame total pointer oldBit elapsed rest
  | cons bit bits ih =>
    let nextElapsed := elapsed+105+2*wordLength (bits.length+1)+2*wordLength pointer
    obtain ⟨e,lastBit,he,hcost⟩ := ih (frame.write pointer bit.toNat) (pointer+1) bit.toNat
      nextElapsed (by omega) (by simp only [List.length_cons] at hcap; omega)
    refine ⟨e,lastBit,?_,?_⟩
    · rw [List.length_cons,show 6*(bits.length+1)+1=6+(6*bits.length+1) by omega,machineSteps_add]
      simp only [List.cons_append]
      rw [machineSteps_answerBits_payload_step _ _ _ _ _ _ _ _ hp,Option.bind_some]
      convert he using 1; simp [answerBitsStoredFrame,storeWordsMemory,MachineState.write,Nat.add_comm,Nat.add_left_comm]
    · have hlen := wordLength_mono (show bits.length+1 ≤ N by simp only [List.length_cons] at hcap; omega)
      have hptr := wordLength_mono (show pointer ≤ N by simp only [List.length_cons] at hcap; omega)
      simp only [List.length_cons]
      dsimp only [nextElapsed] at hcost
      nlinarith only [hcost,hlen,hptr]

/-- The full canonical answer is consumed from the real answer stream, preserving an arbitrary suffix. -/
theorem machineSteps_readAnswerBits (tail : Program) (oracle : Oracle) (frame : MachineState)
    (value base N : ℕ) (hp : 32 ≤ base) (hcap : base+value.bits.length ≤ N)
    (rest : List Bool) (hanswer : frame.answer=encodeNat value++rest) :
    ∃ finalElapsed lastBit,
      machineSteps (readAnswerBitsPrefix++tail) oracle (10*value.bits.length+6)
        (answerBitsEntry frame base) =
        some (answerBitsState (answerBitsStoredFrame frame base value.bits) 13 value.bits.length
          (base+value.bits.length) 0 lastBit finalElapsed rest) ∧
      finalElapsed ≤ frame.elapsed+300*(value.bits.length+1)*wordLength N := by
  obtain ⟨eUnary,hUnary,cUnary⟩ := machineSteps_answerBits_unary tail oracle frame value.bits.length
    0 base (frame.memory 8) (frame.memory 6) (frame.elapsed+17) N (by omega) (value.bits++rest)
  obtain ⟨e,lastBit,hPayload,cPayload⟩ := machineSteps_answerBits_payload tail oracle value.bits frame
    value.bits.length base 0 (eUnary+15+wordLength value.bits.length) N hp hcap rest
  refine ⟨e,lastBit,?_,?_⟩
  · rw [show 10*value.bits.length+6=2+((4*value.bits.length+2)+(1+(6*value.bits.length+1))) by omega,
      machineSteps_add,machineSteps_answerBits_init,Option.bind_some,machineSteps_add]
    rw [hanswer]
    simp only [encodeNat,List.append_assoc,List.cons_append,List.nil_append,Nat.zero_add] at hUnary ⊢
    rw [hUnary,Option.bind_some,machineSteps_add,machineSteps_answerBits_payload_prepare,
      Option.bind_some,hPayload]
  · have hw := wordLength_mono (show value.bits.length ≤ N by omega)
    have hpos := wordLength_pos N
    nlinarith only [cUnary,cPayload,hw,hpos]

theorem answerBitsState_frame (frame : MachineState)
    (pc total pointer remaining bit elapsed : ℕ) (answer : List Bool) :
    let t := answerBitsState frame pc total pointer remaining bit elapsed answer
    t.pc=pc ∧ t.halted=false ∧ t.memory 4=total ∧ t.memory 5=pointer ∧
    t.memory 7=1 ∧ t.memory 8=remaining ∧ t.answer=answer ∧ t.input=frame.input ∧
    t.outputRev=frame.outputRev ∧ t.queryRev=frame.queryRev ∧ t.queriesRev=frame.queriesRev ∧
    t.elapsed=elapsed ∧ (∀ a, a<4 ∨ 8<a → t.memory a=frame.memory a) := by
  simp [answerBitsState]
  intro a ha
  simp [show a ≠ 4 by omega,show a ≠ 5 by omega,show a ≠ 6 by omega,
    show a ≠ 7 by omega,show a ≠ 8 by omega]

/-- Complete actual answer parsing with every stored bit and untouched frame component exposed. -/
theorem machineSteps_readAnswerBits_spec (tail : Program) (oracle : Oracle) (frame : MachineState)
    (value base N : ℕ) (hp : 32 ≤ base) (hcap : base+value.bits.length ≤ N)
    (rest : List Bool) (hanswer : frame.answer=encodeNat value++rest) :
    ∃ result,
      machineSteps (readAnswerBitsPrefix++tail) oracle (10*value.bits.length+6)
        (answerBitsEntry frame base) = some result ∧
      result.pc=13 ∧ result.halted=false ∧ result.memory 4=value.bits.length ∧
      result.memory 5=base+value.bits.length ∧ result.memory 7=1 ∧ result.memory 8=0 ∧
      result.answer=rest ∧ result.input=frame.input ∧ result.outputRev=frame.outputRev ∧
      result.queryRev=frame.queryRev ∧ result.queriesRev=frame.queriesRev ∧
      (∀ i : Fin value.bits.length, result.memory (base+i.val)=value.bits[i.val].toNat) ∧
      (∀ a, a<4 ∨ 8<a →
        result.memory a=storeWordsMemory frame.memory base (value.bits.map Bool.toNat) a) ∧
      result.elapsed ≤ frame.elapsed+300*(value.bits.length+1)*wordLength N := by
  obtain ⟨e,lastBit,hrun,hcost⟩ := machineSteps_readAnswerBits tail oracle frame value base N hp hcap rest hanswer
  let stored := answerBitsStoredFrame frame base value.bits
  let result := answerBitsState stored 13 value.bits.length (base+value.bits.length) 0 lastBit e rest
  have hf := answerBitsState_frame stored 13 value.bits.length (base+value.bits.length) 0 lastBit e rest
  rcases hf with ⟨hpc,hh,h4,h5,h7,h8,ha,hi,ho,hq,hist,ht,hm⟩
  refine ⟨result,hrun,hpc,hh,h4,h5,h7,h8,ha,hi,ho,hq,hist,?_,hm,hcost⟩
  intro i
  rw [hm _ (Or.inr (by omega))]
  change storeWordsMemory frame.memory base (value.bits.map Bool.toNat) (base+i.val)=_
  have hi : i.val < (value.bits.map Bool.toNat).length := by simpa only [List.length_map] using i.isLt
  simpa only [List.getElem_map] using
    storeWordsMemory_get frame.memory base (value.bits.map Bool.toNat) ⟨i.val,hi⟩

end Autoformalization.ReLUQuadrature
