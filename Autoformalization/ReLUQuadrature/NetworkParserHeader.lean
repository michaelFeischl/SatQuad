module

public import Autoformalization.ReLUQuadrature.NetworkParserProgram
public import Autoformalization.ReLUQuadrature.MachineLoops
public import Autoformalization.ReLUQuadrature.MachineMemory
public import Autoformalization.ReLUQuadrature.EncodingSize

/-! Actual layer-tag, width, record-header and row-count parsing in the fixed network parser. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

def parserHeaderInput (frame : MachineState) (base : ℕ) (input : List Bool) : MachineState :=
  { (frame.write 5 base).write 8 1 with pc := 4, input := input, halted := false }

def parserTagCost (tag : Bool) (m : ℕ) : ℕ :=
  34 + if tag then 12+2*m.bits.length+wordLength m else 0

def parserTagState (frame : MachineState) (base : ℕ) (tag : Bool) (m : ℕ)
    (rest : List Bool) : MachineState :=
  let s := ((frame.write 5 base).write 8 1).write 10 tag.toNat
  let s := if tag then s.write 15 m else s
  { s with pc := 7, input := rest, elapsed := frame.elapsed+parserTagCost tag m, halted := false }

def parserWidthsCost (n m : ℕ) : ℕ :=
  27+2*n.bits.length+2*m.bits.length+wordLength n+wordLength m

def parserWidthsState (frame : MachineState) (base : ℕ) (tag : Bool) (n m : ℕ)
    (rest : List Bool) : MachineState :=
  { ((parserTagState frame base tag m rest).write 11 n).write 12 m with
    pc := 9
    elapsed := frame.elapsed+parserTagCost tag m+parserWidthsCost n m }

def parserRecordCost (base n m : ℕ) : ℕ :=
  112+2*wordLength base+2*wordLength (base+1)+2*wordLength (base+2)+wordLength n+wordLength m

def parserRecordState (frame : MachineState) (base : ℕ) (tag : Bool) (n m : ℕ)
    (rest : List Bool) : MachineState :=
  let s := parserWidthsState frame base tag n m rest
  let s := (s.write base tag.toNat).write 5 (base+1)
  let s := (s.write (base+1) n).write 5 (base+2)
  let s := (s.write (base+2) m).write 5 (base+3)
  { s with
    pc := 15
    elapsed := frame.elapsed+parserTagCost tag m+parserWidthsCost n m+parserRecordCost base n m }

def parserHeaderCost (base : ℕ) (tag : Bool) (n m : ℕ) : ℕ :=
  parserTagCost tag m+parserWidthsCost n m+parserRecordCost base n m+15+2*m.bits.length+wordLength m

def parserHeaderResult (frame : MachineState) (base : ℕ) (tag : Bool) (n m : ℕ)
    (rest : List Bool) : MachineState :=
  { (parserRecordState frame base tag n m rest).write 9 m with
    pc := 16
    elapsed := frame.elapsed+parserHeaderCost base tag n m }

theorem machineSteps_parserTag (tail : Program) (oracle : Oracle) (frame : MachineState)
    (base : ℕ) (tag : Bool) (m : ℕ) (rest : List Bool) :
    machineSteps (networkParserPrefix ++ tail) oracle (2+tag.toNat)
      (parserHeaderInput frame base ([tag] ++ (if tag then encodeNat m else []) ++ rest)) =
      some (parserTagState frame base tag m rest) := by
  cases tag <;> simp [machineSteps, machineStep, networkParserPrefix, parserHeaderInput, parserTagState,
    MachineState.write, instructionCost, Instruction.immediates, machineReadCost,
    parserTagCost, wordLength]
  omega

theorem machineSteps_parserWidths (tail : Program) (oracle : Oracle) (frame : MachineState)
    (base : ℕ) (tag : Bool) (n m : ℕ) (rest : List Bool) :
    machineSteps (networkParserPrefix ++ tail) oracle 2
      (parserTagState frame base tag m (encodeNat n ++ (encodeNat m ++ rest))) =
      some (parserWidthsState frame base tag n m rest) := by
  cases tag <;> simp [machineSteps, machineStep, networkParserPrefix, parserTagState, parserWidthsState,
    MachineState.write, instructionCost, Instruction.immediates, machineReadCost,
    parserTagCost, parserWidthsCost, wordLength] <;> omega

private def parserStoreAdvanceCost (pc src base value : ℕ) : ℕ :=
  17+wordLength src+wordLength pc+2*wordLength (pc+1)+wordLength (pc+2)+
    2*wordLength base+wordLength value

private theorem machineSteps_storeAdvance (program : Program) (oracle : Oracle)
    (s : MachineState) (pc src base value : ℕ) (hb : 32 ≤ base)
    (hfetch : program[pc]? = some (.store 5 src))
    (hnext : program[pc+1]? = some (.add 5 5 8))
    (hpc : s.pc=pc) (hhalt : s.halted=false)
    (h5 : s.memory 5=base) (h8 : s.memory 8=1) (hv : s.memory src=value) :
    machineSteps program oracle 2 s =
      some { (s.write base value).write 5 (base+1) with
        pc := pc+2, elapsed := s.elapsed+parserStoreAdvanceCost pc src base value } := by
  have h5b : (5 : ℕ) ≠ base := by omega
  have h8b : (8 : ℕ) ≠ base := by omega
  let u := { s.write base value with
    pc := pc+1
    elapsed := s.elapsed+instructionCost oracle (.store 5 src) s }
  have hs : machineStep program oracle s = some u := by
    simp [machineStep, hpc, hhalt, hfetch, h5, hv, u, MachineState.write]
  have hu5 : u.memory 5=base := by simp [u, MachineState.write, h5b, h5]
  have hu8 : u.memory 8=1 := by simp [u, MachineState.write, h8b, h8]
  have huPC : u.pc=pc+1 := rfl
  have huHalt : u.halted=false := hhalt
  have ht : machineStep program oracle u =
      some { u.write 5 (base+1) with
        pc := pc+2
        elapsed := u.elapsed+instructionCost oracle (.add 5 5 8) u } := by
    simp [machineStep, huPC, huHalt, hnext, hu5, hu8, MachineState.write, Nat.add_assoc]
  have hc : instructionCost oracle (.store 5 src) s +
      instructionCost oracle (.add 5 5 8) u = parserStoreAdvanceCost pc src base value := by
    simp only [instructionCost, Instruction.immediates, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hpc, huPC, h5, hv, hu5, hu8]
    clear hs ht hfetch hnext hpc hhalt h5 h8 hv hu5 hu8 huPC huHalt
    norm_num [parserStoreAdvanceCost, wordLength, Nat.add_assoc]
    omega
  simp only [machineSteps, hs, Option.bind_some, ht]
  simp only [u, MachineState.write]
  congr 2
  exact (Nat.add_assoc _ _ _).trans (congrArg (s.elapsed + ·) hc)

theorem machineSteps_parserRecord (tail : Program) (oracle : Oracle) (frame : MachineState)
    (base : ℕ) (hb : 32 ≤ base) (tag : Bool) (n m : ℕ) (rest : List Bool) :
    machineSteps (networkParserPrefix ++ tail) oracle 6 (parserWidthsState frame base tag n m rest) =
      some (parserRecordState frame base tag n m rest) := by
  let s0 := parserWidthsState frame base tag n m rest
  let s1 := { (s0.write base tag.toNat).write 5 (base+1) with
    pc := 11, elapsed := s0.elapsed+parserStoreAdvanceCost 9 10 base tag.toNat }
  let s2 := { (s1.write (base+1) n).write 5 (base+2) with
    pc := 13, elapsed := s1.elapsed+parserStoreAdvanceCost 11 11 (base+1) n }
  let s3 := { (s2.write (base+2) m).write 5 (base+3) with
    pc := 15, elapsed := s2.elapsed+parserStoreAdvanceCost 13 12 (base+2) m }
  have h1 : machineSteps (networkParserPrefix ++ tail) oracle 2 s0 = some s1 := by
    apply machineSteps_storeAdvance _ oracle s0 9 10 base tag.toNat hb rfl rfl rfl
    all_goals cases tag <;> simp [s0, parserWidthsState, parserTagState, MachineState.write]
  have h2 : machineSteps (networkParserPrefix ++ tail) oracle 2 s1 = some s2 := by
    apply machineSteps_storeAdvance _ oracle s1 11 11 (base+1) n (by omega) rfl rfl rfl
    all_goals cases tag <;> simp [s1, s0, parserWidthsState, parserTagState, MachineState.write,
      show (8 : ℕ) ≠ base by omega, show (11 : ℕ) ≠ base by omega]
  have h3 : machineSteps (networkParserPrefix ++ tail) oracle 2 s2 = some s3 := by
    apply machineSteps_storeAdvance _ oracle s2 13 12 (base+2) m (by omega) rfl rfl rfl
    all_goals cases tag <;> simp [s2, s1, s0, parserWidthsState, parserTagState, MachineState.write,
      show (8 : ℕ) ≠ base by omega, show (12 : ℕ) ≠ base by omega,
      show (8 : ℕ) ≠ base+1 by omega, show (12 : ℕ) ≠ base+1 by omega]
  change machineSteps (networkParserPrefix ++ tail) oracle (2+(2+2)) s0 = _
  rw [machineSteps_add, h1, Option.bind_some, machineSteps_add, h2, Option.bind_some, h3]
  cases tag <;> simp [s3, s2, s1, s0, parserRecordState, parserWidthsState,
    parserStoreAdvanceCost, parserRecordCost, MachineState.write, wordLength] <;> omega

theorem machineSteps_parserRowCount (tail : Program) (oracle : Oracle) (frame : MachineState)
    (base : ℕ) (tag : Bool) (n m : ℕ) (rest : List Bool) :
    machineSteps (networkParserPrefix ++ tail) oracle 1
      (parserRecordState frame base tag n m (encodeNat m ++ rest)) =
      some (parserHeaderResult frame base tag n m rest) := by
  cases tag <;> simp [machineSteps, machineStep, networkParserPrefix, parserTagState,
    parserWidthsState, parserRecordState, parserHeaderResult, MachineState.write,
    instructionCost, Instruction.immediates, machineReadCost, parserHeaderCost,
    parserTagCost, parserWidthsCost, parserRecordCost, wordLength] <;> omega

/-- The real source tag and all redundant width/count fields are consumed before the rows. -/
theorem machineSteps_parserHeader (tail : Program) (oracle : Oracle) (frame : MachineState)
    (base : ℕ) (hb : 32 ≤ base) (tag : Bool) (n m : ℕ) (rest : List Bool) :
    machineSteps (networkParserPrefix ++ tail) oracle (11+tag.toNat)
      (parserHeaderInput frame base
        ([tag] ++ (if tag then encodeNat m else []) ++
          (encodeNat n ++ encodeNat m ++ encodeNat m ++ rest))) =
      some (parserHeaderResult frame base tag n m rest) := by
  rw [show 11+tag.toNat = (2+tag.toNat)+(2+(6+1)) by omega, machineSteps_add,
    machineSteps_parserTag, Option.bind_some, machineSteps_add]
  simp only [List.append_assoc]
  rw [machineSteps_parserWidths, Option.bind_some, machineSteps_add,
    machineSteps_parserRecord tail oracle frame base hb, Option.bind_some, machineSteps_parserRowCount]

theorem parserHeaderCost_le (base n m N : ℕ) (tag : Bool)
    (hb : base+3 ≤ N) (hn : n ≤ N) (hm : m ≤ N) :
    parserHeaderCost base tag n m ≤ 220 * wordLength N := by
  have h0 := wordLength_mono (show base ≤ N by omega)
  have h1 := wordLength_mono (show base+1 ≤ N by omega)
  have h2 := wordLength_mono (show base+2 ≤ N by omega)
  have hnb := bits_length_le_wordLength_of_le hn
  have hmb := bits_length_le_wordLength_of_le hm
  have hnw := wordLength_mono hn
  have hmw := wordLength_mono hm
  have hp := wordLength_pos N
  cases tag <;> simp only [parserHeaderCost, parserTagCost, parserWidthsCost,
    parserRecordCost, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem parserHeaderResult_observations (frame : MachineState) (base : ℕ) (hb : 32 ≤ base)
    (tag : Bool) (n m : ℕ) (rest : List Bool) :
    let t := parserHeaderResult frame base tag n m rest
    t.pc = 16 ∧ t.halted = false ∧ t.memory 5 = base+3 ∧ t.memory 8 = 1 ∧
    t.memory 9 = m ∧ t.memory 10 = tag.toNat ∧ t.memory 11 = n ∧ t.memory 12 = m ∧
    t.memory 13 = frame.memory 13 ∧ t.memory 14 = frame.memory 14 ∧
    t.input = rest ∧ t.answer = frame.answer ∧ t.outputRev = frame.outputRev ∧
    t.queryRev = frame.queryRev ∧ t.queriesRev = frame.queriesRev ∧
    t.elapsed = frame.elapsed+parserHeaderCost base tag n m := by
  have h8 : (8 : ℕ) ≠ base := by omega
  have h10 : (10 : ℕ) ≠ base := by omega
  have h11 : (11 : ℕ) ≠ base := by omega
  have h12 : (12 : ℕ) ≠ base := by omega
  have h13 : (13 : ℕ) ≠ base := by omega
  have h14 : (14 : ℕ) ≠ base := by omega
  have hs (a : ℕ) (ha : a ≤ 14) : a ≠ base+1 ∧ a ≠ base+2 := by omega
  cases tag <;> simp [parserHeaderResult, parserRecordState, parserWidthsState,
    parserTagState, MachineState.write, h8, h10, h11, h12, h13, h14,
    (hs 8 (by omega)).1, (hs 8 (by omega)).2,
    (hs 10 (by omega)).1, (hs 10 (by omega)).2,
    (hs 11 (by omega)).1, (hs 11 (by omega)).2,
    (hs 12 (by omega)).1, (hs 12 (by omega)).2,
    (hs 13 (by omega)).1, (hs 13 (by omega)).2,
    (hs 14 (by omega)).1, (hs 14 (by omega)).2]

/-- Complete data writes outside the parser's explicitly named control registers. -/
theorem parserHeaderResult_memory (frame : MachineState) (base : ℕ) (tag : Bool)
    (n m : ℕ) (rest : List Bool) (a : ℕ)
    (ha5 : a ≠ 5) (ha8 : a ≠ 8) (ha9 : a ≠ 9) (ha10 : a ≠ 10)
    (ha11 : a ≠ 11) (ha12 : a ≠ 12) (ha15 : a ≠ 15) :
    (parserHeaderResult frame base tag n m rest).memory a =
      storeWordsMemory frame.memory base [tag.toNat,n,m] a := by
  cases tag <;> simp [parserHeaderResult, parserRecordState, parserWidthsState,
    parserTagState, MachineState.write, storeWordsMemory, ha5, ha8, ha9, ha10,
    ha11, ha12, ha15, Nat.add_assoc]

end Autoformalization.ReLUQuadrature
