module

public import Autoformalization.ReLUQuadrature.MachineTemplateGate

/-! Straight-line machine programs determined only by a fixed three-input circuit template. -/

@[expose] public section

namespace Autoformalization.ReLUQuadrature

/-- Template-only instruction compilation; runtime input-map, wire and heap values occur in no instruction data. -/
def GateChain.templateProgram : {l : ℕ} → GateChain 3 l → Program
  | _, .inputs => []
  | _, .append prior gate => prior.templateProgram ++
      relocateProgram prior.templateProgram.length (templateGatePrefix gate)

/-- Each source template gate contributes at most twelve actual instructions. -/
theorem GateChain.templateProgram_length_le {l : ℕ} (chain : GateChain 3 l) :
    chain.templateProgram.length ≤ 12 * chain.gateCount := by
  induction chain with
  | inputs => rfl
  | append prior gate ih =>
    have hg := templateGatePrefix_length_le gate
    simp only [templateProgram, List.length_append, relocateProgram_length, gateCount]
    omega

/-- Literal template records after substitution of the caller's actual input-map/base registers. -/
def GateChain.templateWords {l : ℕ} (chain : GateChain 3 l) (frame : MachineState) : List ℕ :=
  (chain.spliceRecords (frame.memory 27) (fun i => frame.memory (24 + i.val))).flatMap GateRecord.words

theorem GateChain.templateWords_append {l : ℕ} (chain : GateChain 3 l) (g : Gate l)
    (frame : MachineState) :
    (chain.append g).templateWords frame = chain.templateWords frame ++ (templateGateRecord frame g).words := by
  simp [templateWords, spliceRecords, templateGateRecord]

theorem GateChain.templateWords_length {l : ℕ} (chain : GateChain 3 l) (frame : MachineState) :
    (chain.templateWords frame).length = 3 * chain.gateCount := by
  induction chain with
  | inputs => rfl
  | append prior gate ih =>
    rw [templateWords_append, List.length_append, GateRecord.words_length, ih]
    simp only [gateCount]
    omega

/-- Observable postcondition for actual template generation; it is never an input correctness premise. -/
structure TemplatePost (before after : MachineState) (words : List ℕ) (gates codeLength : ℕ) : Prop where
  pc_eq : after.pc = codeLength
  halted_eq : after.halted = false
  wire_eq : after.memory 8 = before.memory 8 + gates
  pointer_eq : after.memory 12 = before.memory 12 + words.length
  one_eq : after.memory 14 = 1
  input_eq : after.input = before.input
  answer_eq : after.answer = before.answer
  output_eq : after.outputRev = before.outputRev
  query_eq : after.queryRev = before.queryRev
  history_eq : after.queriesRev = before.queriesRev
  memory_eq : ∀ i, i ≠ 8 → i ≠ 9 → i ≠ 10 → i ≠ 11 → i ≠ 12 → i ≠ 14 →
    after.memory i = storeWordsMemory before.memory (before.memory 12) words i

/-- The per-gate operational theorem's concrete result satisfies the exact RAM append postcondition. -/
theorem templateGateResult_post (frame : MachineState) {l : ℕ} (g : Gate l) (elapsed : ℕ)
    (hheap : 32 ≤ frame.memory 12) :
    TemplatePost frame (templateGateResult frame g elapsed) (templateGateRecord frame g).words
      1 (templateGatePrefix g).length := by
  rcases templateGateResult_frame frame g elapsed hheap with
    ⟨hpc, hh, hw, hp, hone, hi, ha, ho, hq, hqs, _⟩
  exact ⟨hpc, hh, hw, by simpa only [GateRecord.words_length] using hp, hone,
    hi, ha, ho, hq, hqs, templateGateResult_memory frame g elapsed⟩

/-- Local replay may normalize control/time without changing any source data used by the postcondition. -/
theorem TemplatePost.reset_source {before after : MachineState} {words : List ℕ} {gates length : ℕ}
    (pc elapsed : ℕ) (h : TemplatePost { before with pc := pc, elapsed := elapsed } after words gates length) :
    TemplatePost before after words gates length :=
  ⟨h.pc_eq, h.halted_eq, h.wire_eq, h.pointer_eq, h.one_eq, h.input_eq,
    h.answer_eq, h.output_eq, h.query_eq, h.history_eq, h.memory_eq⟩

/-- Sequential real append results combine by the actual contiguous storeWordsMemory operation. -/
theorem TemplatePost.compose {before middle after : MachineState} {xs ys : List ℕ}
    {gates₁ gates₂ length₁ length₂ : ℕ}
    (h₁ : TemplatePost before middle xs gates₁ length₁)
    (h₂ : TemplatePost middle after ys gates₂ length₂) (elapsed : ℕ) :
    TemplatePost before (after.relocate length₁ elapsed) (xs ++ ys) (gates₁ + gates₂) (length₁ + length₂) := by
  refine ⟨?_, h₂.halted_eq, ?_, ?_, h₂.one_eq, h₂.input_eq.trans h₁.input_eq,
    h₂.answer_eq.trans h₁.answer_eq, h₂.output_eq.trans h₁.output_eq,
    h₂.query_eq.trans h₁.query_eq, h₂.history_eq.trans h₁.history_eq, ?_⟩
  · simp only [MachineState.relocate, h₂.pc_eq]
  · change after.memory 8 = before.memory 8 + (gates₁ + gates₂)
    rw [h₂.wire_eq, h₁.wire_eq, Nat.add_assoc]
  · change after.memory 12 = before.memory 12 + (xs ++ ys).length
    rw [h₂.pointer_eq, h₁.pointer_eq, List.length_append, Nat.add_assoc]
  · intro i h8 h9 h10 h11 h12 h14
    change after.memory i = _
    rw [h₂.memory_eq i h8 h9 h10 h11 h12 h14, h₁.pointer_eq, storeWordsMemory_append]
    exact storeWordsMemory_congr_at _ _ _ _ i (h₁.memory_eq i h8 h9 h10 h11 h12 h14)

/-- Cells below the heap and outside the six controls retain their exact input values. -/
theorem TemplatePost.memory_below {before after : MachineState} {words : List ℕ} {gates length : ℕ}
    (h : TemplatePost before after words gates length) (i : ℕ) (h8 : i ≠ 8) (h9 : i ≠ 9)
    (h10 : i ≠ 10) (h11 : i ≠ 11) (h12 : i ≠ 12) (h14 : i ≠ 14)
    (hi : i < before.memory 12) : after.memory i = before.memory i := by
  rw [h.memory_eq i h8 h9 h10 h11 h12 h14]
  exact storeWordsMemory_outside _ _ _ _ (Or.inl hi)

/-- The saved base and three input references survive all actual heap appends. -/
theorem TemplatePost.template_map {before after : MachineState} {words : List ℕ} {gates length : ℕ}
    (h : TemplatePost before after words gates length) (hheap : 32 ≤ before.memory 12) :
    after.memory 27 = before.memory 27 ∧
      ∀ i : Fin 3, after.memory (24 + i.val) = before.memory (24 + i.val) := by
  constructor
  · exact h.memory_below 27 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by omega)
  · intro i
    have hi := i.isLt
    exact h.memory_below (24 + i.val) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)

/-- Real instruction execution for a fixed template, including every relocated block and RAM append. -/
theorem machineSteps_templateChain (tail : Program) (oracle : Oracle) {l : ℕ}
    (chain : GateChain 3 l) (frame : MachineState) (cap codeCap : ℕ)
    (hpc : frame.pc = 0) (hrun : frame.halted = false) (hone : frame.memory 14 = 1)
    (hheap : 32 ≤ frame.memory 12) (hwire : frame.memory 8 = frame.memory 27)
    (hheapCap : frame.memory 12 + 3 * chain.gateCount ≤ cap)
    (hmeta : 24 + l ≤ cap) (hglobal : frame.memory 27 + (l - 3) ≤ cap)
    (hinputs : ∀ i : Fin 3, frame.memory (24 + i.val) ≤ cap)
    (hcode : chain.templateProgram.length ≤ codeCap) :
    ∃ result,
      machineSteps (chain.templateProgram ++ tail) oracle chain.templateProgram.length frame = some result ∧
      TemplatePost frame result (chain.templateWords frame) chain.gateCount chain.templateProgram.length ∧
      result.elapsed ≤ frame.elapsed + (400 + 36 * wordLength codeCap) * wordLength cap * chain.gateCount := by
  induction chain generalizing frame tail with
  | inputs =>
    refine ⟨frame, rfl, ?_, ?_⟩
    · exact ⟨hpc, hrun, by simp [GateChain.gateCount], by simp [GateChain.templateWords, GateChain.spliceRecords],
        hone, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ _ => rfl⟩
    · simp [GateChain.gateCount]
  | @append l prior gate ih =>
    have hw := prior.wireCount_eq
    have hpriorCode : prior.templateProgram.length ≤ codeCap := by
      simp only [GateChain.templateProgram, List.length_append, relocateProgram_length] at hcode
      omega
    obtain ⟨middle, hpriorRun, hpriorPost, hpriorCost⟩ :=
      ih (relocateProgram prior.templateProgram.length (templateGatePrefix gate) ++ tail) frame
        hpc hrun hone hheap hwire (by simp only [GateChain.gateCount] at hheapCap; omega)
        (by omega) (by omega) hinputs hpriorCode
    have hmap := hpriorPost.template_map hheap
    let localFrame : MachineState := { middle with pc := 0, elapsed := 0 }
    have hlHeap : 32 ≤ localFrame.memory 12 := by
      change 32 ≤ middle.memory 12
      rw [hpriorPost.pointer_eq, GateChain.templateWords_length]
      omega
    have hlHeapCap : localFrame.memory 12 + 2 ≤ cap := by
      change middle.memory 12 + 2 ≤ cap
      rw [hpriorPost.pointer_eq, GateChain.templateWords_length]
      simp only [GateChain.gateCount] at hheapCap
      omega
    have hlWireCap : localFrame.memory 8 ≤ cap := by
      change middle.memory 8 ≤ cap
      rw [hpriorPost.wire_eq, hwire]
      omega
    have hlGlobal : localFrame.memory 27 + (l - 3) ≤ cap := by
      change middle.memory 27 + (l - 3) ≤ cap
      rw [hmap.1]
      omega
    have hlInputs : ∀ i : Fin 3, localFrame.memory (24 + i.val) ≤ cap := by
      intro i
      change middle.memory (24 + i.val) ≤ cap
      rw [hmap.2 i]
      exact hinputs i
    obtain ⟨gateElapsed, hgateRun, hgateCost⟩ := machineSteps_templateGate [] oracle localFrame gate cap
      rfl hpriorPost.halted_eq hpriorPost.one_eq hlHeap hlHeapCap hlWireCap (by omega) hlGlobal hlInputs
    simp only [List.append_nil] at hgateRun
    have hgatePost := (templateGateResult_post localFrame gate gateElapsed hlHeap).reset_source 0 0
    have hrecord : templateGateRecord localFrame gate = templateGateRecord frame gate :=
      templateGateRecord_congr localFrame frame gate hmap.1 hmap.2
    rw [hrecord] at hgatePost
    obtain ⟨elapsed, he, hc⟩ := machineSteps_relocate prior.templateProgram (templateGatePrefix gate) tail
      prior.templateProgram.length rfl oracle (templateGatePrefix gate).length _ _ hgateRun middle.elapsed
    have hentry : localFrame.relocate prior.templateProgram.length middle.elapsed = middle := by
      change { middle with pc := prior.templateProgram.length + 0, elapsed := middle.elapsed } = middle
      rw [Nat.add_zero, ← hpriorPost.pc_eq]
    rw [hentry] at he
    refine ⟨(templateGateResult localFrame gate gateElapsed).relocate prior.templateProgram.length elapsed,
      ?_, ?_, ?_⟩
    · have hpRun : machineSteps ((prior.append gate).templateProgram ++ tail) oracle
          prior.templateProgram.length frame = some middle := by
        simpa only [GateChain.templateProgram, List.append_assoc] using hpriorRun
      simp only [GateChain.templateProgram, List.length_append, relocateProgram_length]
      simp only [GateChain.templateProgram] at hpRun
      rw [machineSteps_add, hpRun, Option.bind_some]
      exact he
    · simpa only [GateChain.templateWords_append, GateChain.gateCount, GateChain.templateProgram,
        List.length_append, relocateProgram_length] using hpriorPost.compose hgatePost elapsed
    · change elapsed + 0 ≤ middle.elapsed + gateElapsed +
        (templateGatePrefix gate).length * (3 * wordLength prior.templateProgram.length) at hc
      change gateElapsed ≤ 0 + 400 * wordLength cap at hgateCost
      have hlen := templateGatePrefix_length_le gate
      have hcodeWord := wordLength_mono hpriorCode
      have hrel : (templateGatePrefix gate).length * (3 * wordLength prior.templateProgram.length) ≤
          36 * wordLength codeCap := by
        have h := Nat.mul_le_mul hlen (Nat.mul_le_mul_left 3 hcodeWord)
        omega
      have hpos := wordLength_pos cap
      have hrelWord : 36 * wordLength codeCap ≤ 36 * wordLength codeCap * wordLength cap := by
        have h := Nat.mul_le_mul_left (36 * wordLength codeCap) (show 1 ≤ wordLength cap by omega)
        simpa only [Nat.mul_one] using h
      let K := (400 + 36 * wordLength codeCap) * wordLength cap
      have hstep : elapsed ≤ middle.elapsed + K := by
        dsimp only [K]
        rw [Nat.add_mul]
        omega
      change middle.elapsed ≤ frame.elapsed + K * prior.gateCount at hpriorCost
      change elapsed ≤ frame.elapsed + K * (prior.gateCount + 1)
      rw [Nat.mul_add, Nat.mul_one]
      omega

end Autoformalization.ReLUQuadrature
