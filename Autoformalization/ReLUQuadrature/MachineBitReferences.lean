module

public import Autoformalization.ReLUQuadrature.MachineBitReferencesSteps
import Mathlib.Tactic.Linarith

/-! Complete actual binary reference-table construction at the magnitude's true word cost. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

theorem machineSteps_bitReferences_one (tail : Program) (o : Oracle) (frame : MachineState)
    (count pointer value scratch n elapsed : ℕ) (negate : Bool) (hp : 32 ≤ pointer) :
    machineSteps (bitReferencesPrefix++tail) o 9
      (bitReferencesState frame 1 (count+1) (pointer+1) value scratch n negate elapsed)=
      some (bitReferencesState (frame.write pointer (bitReference value n negate)) 1 count pointer
        (value/2) (bitReference value n negate) n negate
        (elapsed+151+2*wordLength (count+1)+wordLength (pointer+1)+wordLength pointer+
          2*wordLength value+wordLength n+wordLength (bitReference value n negate))) := by
  rw [show 9=3+(2+(1+3)) from rfl,machineSteps_add,machineSteps_bitReferences_extract,
    Option.bind_some,machineSteps_add,machineSteps_bitReferences_reference,
    Option.bind_some,machineSteps_add,machineSteps_bitReferences_store _ _ _ _ _ _ _ _ _ _ hp,
    Option.bind_some,machineSteps_bitReferences_advance]
  congr 2
  omega

def bitReferencesStoredFrame (s : MachineState) (B base value n : ℕ) (negate : Bool) : MachineState :=
  {s with memory:=storeWordsMemory s.memory base (bitReferenceWords B value n negate)}

/-- Every physical store is executed right-to-left; no prebuilt bit array is passed to the machine. -/
theorem machineSteps_bitReferences_loop (tail : Program) (o : Oracle) (frame : MachineState)
    (B base value scratch n elapsed cap : ℕ) (negate : Bool)
    (hbase : 32 ≤ base) (hend : base+B ≤ cap) (hn : n+1 ≤ cap) :
    ∃ finalElapsed finalScratch,
      machineSteps (bitReferencesPrefix++tail) o (9*B+1)
        (bitReferencesState frame 1 B (base+B) value scratch n negate elapsed)=
        some (bitReferencesState (bitReferencesStoredFrame frame B base value n negate)
          10 0 base (value/2^B) finalScratch n negate finalElapsed) ∧
      finalElapsed ≤ elapsed+(151+6*wordLength cap+2*wordLength value)*B+13 := by
  induction B generalizing frame value scratch elapsed with
  | zero =>
    refine ⟨elapsed+13,scratch,?_,by simp⟩
    simpa [bitReferencesStoredFrame,bitReferenceWords,storeWordsMemory] using
      machineSteps_bitReferences_zero tail o frame base value scratch n elapsed negate
  | succ B ih =>
    let ref := bitReference value n negate
    let nextElapsed := elapsed+151+2*wordLength (B+1)+wordLength (base+B+1)+wordLength (base+B)+
      2*wordLength value+wordLength n+wordLength ref
    obtain ⟨e,sc,hr,hc⟩ := ih (frame.write (base+B) ref) (value/2) ref nextElapsed (by omega)
    have hstored : bitReferencesStoredFrame (frame.write (base+B) ref) B base (value/2) n negate=
        bitReferencesStoredFrame frame (B+1) base value n negate := by
      unfold bitReferencesStoredFrame
      congr 1
      exact (storeWordsMemory_bitReferenceWords_succ frame.memory base B value n negate).symm
    have hdiv : value/2/2^B=value/2^(B+1) := by
      rw [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm 2]
    refine ⟨e,sc,?_,?_⟩
    · rw [show 9*(B+1)+1=9+(9*B+1) by omega,machineSteps_add,
        show base+(B+1)=base+B+1 by omega,
        machineSteps_bitReferences_one _ _ _ _ _ _ _ _ _ _ (by omega),Option.bind_some]
      simpa only [hstored,hdiv] using hr
    · have hb := wordLength_mono (show B+1 ≤ cap by omega)
      have hp := wordLength_mono (show base+B+1 ≤ cap by omega)
      have hp' := wordLength_mono (show base+B ≤ cap by omega)
      have hn' := wordLength_mono (show n ≤ cap by omega)
      have href : ref ≤ cap := by
        have ht := Bool.toNat_le (Bool.xor (value.testBit 0) negate)
        dsimp [ref,bitReference]
        omega
      have hwr := wordLength_mono href
      have hshift := wordLength_mono (Nat.div_le_self value 2)
      have hscaled := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 hshift)
      dsimp only [nextElapsed] at hc
      nlinarith only [hc,hb,hp,hp',hn',hwr,hscaled]

def bitReferencesInitResult (s : MachineState) : MachineState :=
  {s.write 7 1 with pc:=1,elapsed:=s.elapsed+8}

theorem machineSteps_bitReferences_init (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (bitReferencesPrefix++tail) o 1 s=some (bitReferencesInitResult s) := by
  simp [machineSteps,machineStep,bitReferencesPrefix,bitReferencesInitResult,hp,hh,
    instructionCost,Instruction.immediates,wordLength,MachineState.write]

/-- The exact observed source registers enter the invariant after the real one-initialization instruction. -/
theorem bitReferencesInitResult_eq (s : MachineState) (B base value n : ℕ) (negate : Bool)
    (hh : s.halted=false) (h4 : s.memory 4=B) (h5 : s.memory 5=base+B)
    (h6 : s.memory 6=value) (h17 : s.memory 17=n) (h24 : s.memory 24=negate.toNat) :
    bitReferencesInitResult s=
      bitReferencesState s 1 B (base+B) value (s.memory 9) n negate (s.elapsed+8) := by
  simp only [bitReferencesInitResult,bitReferencesState,MachineState.write,hh]
  congr 1
  funext i
  by_cases h4' : i=4 <;> by_cases h5' : i=5 <;> by_cases h6' : i=6 <;>
    by_cases h7' : i=7 <;> by_cases h9' : i=9 <;> by_cases h17' : i=17 <;>
    by_cases h24' : i=24 <;> simp_all

/-- Actual arbitrary-magnitude generation: only addresses/references have a cap; magnitude has its own bit cost. -/
theorem machineSteps_bitReferences (tail : Program) (o : Oracle) (s : MachineState)
    (B base value n cap : ℕ) (negate : Bool) (hp : s.pc=0) (hh : s.halted=false)
    (h4 : s.memory 4=B) (h5 : s.memory 5=base+B) (h6 : s.memory 6=value)
    (h17 : s.memory 17=n) (h24 : s.memory 24=negate.toNat)
    (hbase : 32 ≤ base) (hend : base+B ≤ cap) (hn : n+1 ≤ cap) :
    ∃ result,
      machineSteps (bitReferencesPrefix++tail) o (9*B+2) s=some result ∧
      result.pc=10 ∧ result.halted=false ∧ result.memory 4=0 ∧ result.memory 5=base ∧
      result.memory 6=value/2^B ∧ result.memory 7=1 ∧ result.memory 17=n ∧ result.memory 24=negate.toNat ∧
      (∀ i : Fin B, result.memory (base+i.val)=n+(Bool.xor (value.testBit (B-1-i.val)) negate).toNat) ∧
      (∀ a, a≠4 → a≠5 → a≠6 → a≠7 → a≠9 → (a < base ∨ base+B ≤ a) → result.memory a=s.memory a) ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.outputRev=s.outputRev ∧
      result.queryRev=s.queryRev ∧ result.queriesRev=s.queriesRev ∧
      result.elapsed ≤ s.elapsed+200*(B+1)*(wordLength cap+wordLength value) := by
  obtain ⟨e,sc,hr,hc⟩ := machineSteps_bitReferences_loop tail o s B base value (s.memory 9) n
    (s.elapsed+8) cap negate hbase hend hn
  have hi := machineSteps_bitReferences_init tail o s hp hh
  rw [bitReferencesInitResult_eq s B base value n negate hh h4 h5 h6 h17 h24] at hi
  let result := bitReferencesState (bitReferencesStoredFrame s B base value n negate)
    10 0 base (value/2^B) sc n negate e
  refine ⟨result,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
  · rw [show 9*B+2=1+(9*B+1) by omega,machineSteps_add,hi,Option.bind_some]
    exact hr
  · intro i
    change (bitReferencesState _ _ _ _ _ _ _ _ _).memory (base+i.val)=_
    simp only [bitReferencesState,show base+i.val≠4 by omega,show base+i.val≠5 by omega,
      show base+i.val≠6 by omega,show base+i.val≠7 by omega,show base+i.val≠9 by omega,
      show base+i.val≠17 by omega,show base+i.val≠24 by omega,↓reduceIte,bitReferencesStoredFrame]
    simpa only [bitReferenceWords_get] using storeWordsMemory_get s.memory base
      (bitReferenceWords B value n negate) ⟨i.val,by rw [bitReferenceWords_length]; exact i.isLt⟩
  · intro a h4' h5' h6' h7' h9' hout
    change (bitReferencesState _ _ _ _ _ _ _ _ _).memory a=_
    simp only [bitReferencesState,h4',h5',h6',h7',h9',↓reduceIte]
    by_cases h17' : a=17
    · subst a; simp [h17]
    by_cases h24' : a=24
    · subst a; simp [h17',h24]
    simp only [h17',h24',↓reduceIte,bitReferencesStoredFrame]
    exact storeWordsMemory_outside s.memory base (bitReferenceWords B value n negate) a
      (by simpa only [bitReferenceWords_length] using hout)
  · have hW := wordLength_pos cap
    have hV := wordLength_pos value
    change e≤_
    nlinarith only [hc,hW,hV]

end Autoformalization.ReLUQuadrature
