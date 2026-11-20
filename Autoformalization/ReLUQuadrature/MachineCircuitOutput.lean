module

public import Autoformalization.ReLUQuadrature.MachineCircuitOutputSteps

/-! Fixed actual serialization of a whole circuit from its gate and output-index RAM tables. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- A nonhalting circuit serialization prefix, including actual control preparation for both RAM loops. -/
theorem machineSteps_circuitOutput_prefix {m k : ℕ} (c : BooleanCircuit m k)
    (tail : Program) (o : Oracle) (s : MachineState) (gatePointer outputPointer cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (hm : s.memory 0=m) (hk : s.memory 1=k)
    (hG : s.memory 16=c.gateCount) (hgp : s.memory 17=gatePointer) (hop : s.memory 18=outputPointer)
    (hgateBase : 32 ≤ gatePointer) (houtBase : 32 ≤ outputPointer)
    (hgateEnd : gatePointer+c.chain.ramWords.length ≤ cap) (houtEnd : outputPointer+k ≤ cap)
    (hwire : c.wires+2 ≤ cap)
    (hgateRAM : ∀ i : Fin c.chain.ramWords.length,
      s.memory (gatePointer+i.val)=c.chain.ramWords[i.val])
    (houtRAM : ∀ i : Fin k, s.memory (outputPointer+i.val)=(c.outputs i).val) :
    ∃ steps result,
      steps ≤ 19*c.gateCount+6*k+12 ∧
      machineSteps (circuitOutputPrefix++tail) o steps s=some result ∧
      result.pc=45 ∧ result.halted=false ∧ result.outputBits=s.outputBits++c.encode ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.queryRev=s.queryRev ∧
      result.queriesRev=s.queriesRev ∧
      (∀ i, i < 4 ∨ i=8 ∨ 15 < i → result.memory i=s.memory i) ∧
      result.elapsed ≤ s.elapsed+800*(c.gateCount+k+1)*wordLength cap := by
  let header := circuitOutputHeaderResult s
  let localGate := {header with pc:=0,elapsed:=0}
  have hentry : gateRecordsEntry localGate gatePointer c.chain.gateCount=localGate := by
    simp only [gateRecordsEntry,localGate,header,circuitOutputHeaderResult,MachineState.write,hgp,hG]
    congr 1
    · funext i
      by_cases h12 : i=12  <;> by_cases h13 : i=13  <;> simp [h12,h13,BooleanCircuit.gateCount]
    · exact hh.symm
  have hgateMem : ∀ i : Fin c.chain.ramWords.length,
      localGate.memory (gatePointer+i.val)=c.chain.ramWords[i.val] := by
    intro i
    simpa [localGate,header,circuitOutputHeaderResult,MachineState.write,
      show gatePointer+i.val ≠ 12 by omega,show gatePointer+i.val ≠ 13 by omega] using hgateRAM i
  obtain ⟨gateSteps,g,hsG,hrG,hpcG,hhG,hiG,haG,hqG,histG,hoG,hptrG,hcountG,hmemG,hcostG⟩ :=
    machineSteps_gateRecords_output_spec [] o localGate c.chain gatePointer cap hgateBase hgateEnd hwire hgateMem
  rw [hentry] at hrG
  simp only [List.append_nil] at hrG
  obtain ⟨gateTime,hgate,hrelG⟩ := machineSteps_relocate circuitOutputHeader gateRecordsOutputPrefix
    (circuitOutputBridge++relocateProgram 37 emitWordsPrefix++tail) 5 rfl o gateSteps localGate g hrG header.elapsed
  have hgateEntry : localGate.relocate 5 header.elapsed=header := rfl
  rw [hgateEntry] at hgate
  let actualGate := g.relocate 5 gateTime
  have hgateRun : machineSteps (circuitOutputPrefix++tail) o gateSteps header=some actualGate := by
    simpa only [circuitOutputPrefix,List.append_assoc] using hgate
  have hheaderRun : machineSteps (circuitOutputPrefix++tail) o 5 s=some header := by
    simpa only [circuitOutputPrefix,List.append_assoc] using
      machineSteps_circuitOutput_header (relocateProgram 5 gateRecordsOutputPrefix++
        circuitOutputBridge++relocateProgram 37 emitWordsPrefix++tail) o s hp hh
  have hmetadata (i : ℕ) (hi : i < 9 ∨ 15 < i) : actualGate.memory i=s.memory i := by
    change g.memory i=s.memory i
    rw [hmemG i hi]
    simp [localGate,header,circuitOutputHeaderResult,MachineState.write,
      show i ≠ 12 by omega,show i ≠ 13 by omega]
  have hgatePc : actualGate.pc=35 := by change 5+g.pc=35; omega
  let bridged := circuitOutputBridgeResult actualGate
  let pre := circuitOutputHeader++relocateProgram 5 gateRecordsOutputPrefix++circuitOutputBridge
  have hpre : pre.length=37 := by simp [pre,circuitOutputHeader,circuitOutputBridge]
  have hbridgeRun : machineSteps (circuitOutputPrefix++tail) o 2 actualGate=some bridged := by
    have hlen : (circuitOutputHeader++relocateProgram 5 gateRecordsOutputPrefix).length=35 := by
      simp [circuitOutputHeader]
    have h := machineSteps_circuitOutput_bridge (circuitOutputHeader++relocateProgram 5 gateRecordsOutputPrefix)
      (relocateProgram 37 emitWordsPrefix++tail) hlen o actualGate hgatePc hhG
    simpa only [circuitOutputPrefix,List.append_assoc] using h
  let localWords := {bridged with pc:=0,elapsed:=0}
  have hwcount : localWords.memory 4=c.outputWords.length := by
    simp [localWords,bridged,circuitOutputBridgeResult,MachineState.write,hmetadata,hk,c.outputWords_length]
  have hwptr : localWords.memory 5=outputPointer := by
    simp [localWords,bridged,circuitOutputBridgeResult,MachineState.write,hmetadata,hop]
  have hwmem : ∀ i : Fin c.outputWords.length,
      localWords.memory (outputPointer+i.val)=c.outputWords[i.val] := by
    intro i
    have hi : i.val < k := by simpa only [c.outputWords_length] using i.isLt
    have hmem := houtRAM ⟨i.val,hi⟩
    simpa [localWords,bridged,circuitOutputBridgeResult,MachineState.write,
      show outputPointer+i.val ≠ 4 by omega,show outputPointer+i.val ≠ 5 by omega,
      hmetadata (outputPointer+i.val) (Or.inr (by omega)),BooleanCircuit.outputWords] using hmem
  have hwvals : ∀ v∈c.outputWords,v ≤ cap := by
    intro v hv
    have h := c.outputWords_lt v hv
    omega
  obtain ⟨w,hrW,hpcW,hhW,hoW,hcountW,hptrW,hmemW,hiW,haW,hqW,histW,hcostW⟩ :=
    machineSteps_emitWords [] o localWords outputPointer cap c.outputWords rfl hhG hwcount hwptr
      houtBase (by simpa only [c.outputWords_length] using houtEnd) hwmem hwvals
  simp only [List.append_nil,c.outputWords_length] at hrW
  obtain ⟨wordTime,hwords,hrelW⟩ := machineSteps_relocate pre emitWordsPrefix tail 37 hpre o
    (6*k+3) localWords w hrW bridged.elapsed
  have hwordEntry : localWords.relocate 37 bridged.elapsed=bridged := rfl
  rw [hwordEntry] at hwords
  let result := w.relocate 37 wordTime
  have hwordsRun : machineSteps (circuitOutputPrefix++tail) o (6*k+3) bridged=some result := by
    simpa only [pre,circuitOutputPrefix] using hwords
  refine ⟨5+gateSteps+2+(6*k+3),result,by change gateSteps ≤ 19*c.gateCount+2 at hsG; omega,
    ?_,?_,hhW,?_,hiW.trans hiG,haW.trans haG,hqW.trans hqG,histW.trans histG,?_,?_⟩
  · rw [machineSteps_add,machineSteps_add,machineSteps_add,hheaderRun,Option.bind_some,
      hgateRun,Option.bind_some,hbridgeRun,Option.bind_some]
    exact hwordsRun
  · change 37+w.pc=45
    omega
  · change w.outputBits=s.outputBits++c.encode
    rw [hoW]
    change actualGate.outputBits++encodeList encodeNat c.outputWords=_
    change g.outputBits++encodeList encodeNat c.outputWords=_
    rw [hoG,c.outputWords_encoding]
    simp [localGate,header,circuitOutputHeaderResult,circuitOutputHeaderBytes,MachineState.outputBits,
      BooleanCircuit.encode,hm,hk,hG,List.reverse_append,List.append_assoc]
  · intro i hi
    change w.memory i=s.memory i
    rw [hmemW i (by omega)]
    simp only [localWords,bridged,circuitOutputBridgeResult,MachineState.write,
      show i ≠ 4 by omega,show i ≠ 5 by omega,↓reduceIte]
    exact hmetadata i (by omega)
  · have hwireCount := c.chain.wireCount_eq
    have hmcap : m ≤ cap := by omega
    have hkcap : k ≤ cap := by omega
    have hGcap : c.gateCount ≤ cap := by change c.chain.gateCount ≤ cap; omega
    have hgpCap : gatePointer ≤ cap := by omega
    have hopCap : outputPointer ≤ cap := by omega
    have hK := wordLength_pos cap
    have hheaderCost : circuitOutputHeaderCost s ≤ 66*wordLength cap := by
      have h0 := encodeNat_length_le_of_le hmcap
      have h1 := encodeNat_length_le_of_le hkcap
      have h16 := encodeNat_length_le_of_le hGcap
      have w0 := wordLength_mono hmcap
      have w1 := wordLength_mono hkcap
      have w16 := wordLength_mono hGcap
      have w17 := wordLength_mono hgpCap
      unfold circuitOutputHeaderCost
      rw [hm,hk,hG,hgp]
      omega
    have hbridgeCost : circuitOutputBridgeCost actualGate ≤ 42*wordLength cap := by
      have w1 := wordLength_mono hkcap
      have w18 := wordLength_mono hopCap
      simp only [circuitOutputBridgeCost,hmetadata 1 (by omega),hmetadata 18 (by omega),hk,hop]
      omega
    change gateTime+0 ≤ header.elapsed+g.elapsed+gateSteps*(3*wordLength 5) at hrelG
    change g.elapsed ≤ 0+500*c.gateCount*wordLength cap+24 at hcostG
    change wordTime+0 ≤ bridged.elapsed+w.elapsed+(6*k+3)*(3*wordLength 37) at hrelW
    change w.elapsed ≤ 0+100*(c.outputWords.length+1)*wordLength cap at hcostW
    rw [c.outputWords_length] at hcostW
    rw [show wordLength 5=3 from rfl] at hrelG
    rw [show wordLength 37=6 from rfl] at hrelW
    change gateTime+0 ≤ s.elapsed+circuitOutputHeaderCost s+g.elapsed+gateSteps*(3*3) at hrelG
    change wordTime+0 ≤ gateTime+circuitOutputBridgeCost actualGate+w.elapsed+(6*k+3)*(3*6) at hrelW
    change gateSteps ≤ 19*c.gateCount+2 at hsG
    change wordTime ≤ _
    nlinarith only [hrelG,hcostG,hrelW,hcostW,hheaderCost,hbridgeCost,hsG,hK]

/-- The real final halt returns the exact frozen circuit encoding, including every output-list prefix. -/
theorem machineRunFrom_circuitOutput {m k : ℕ} (c : BooleanCircuit m k)
    (tail : Program) (o : Oracle) (s : MachineState) (gatePointer outputPointer cap : ℕ)
    (hp : s.pc=0) (hh : s.halted=false) (hm : s.memory 0=m) (hk : s.memory 1=k)
    (hG : s.memory 16=c.gateCount) (hgp : s.memory 17=gatePointer) (hop : s.memory 18=outputPointer)
    (hgateBase : 32 ≤ gatePointer) (houtBase : 32 ≤ outputPointer)
    (hgateEnd : gatePointer+c.chain.ramWords.length ≤ cap) (houtEnd : outputPointer+k ≤ cap)
    (hwire : c.wires+2 ≤ cap)
    (hgateRAM : ∀ i : Fin c.chain.ramWords.length,
      s.memory (gatePointer+i.val)=c.chain.ramWords[i.val])
    (houtRAM : ∀ i : Fin k, s.memory (outputPointer+i.val)=(c.outputs i).val) :
    ∃ steps result,
      steps ≤ 19*c.gateCount+6*k+13 ∧
      machineSteps (circuitOutputProgram tail) o steps s=some result ∧
      machineRunFrom (circuitOutputProgram tail) o steps s=some result ∧
      result.pc=46 ∧ result.halted=true ∧ result.outputBits=s.outputBits++c.encode ∧
      result.input=s.input ∧ result.answer=s.answer ∧ result.queryRev=s.queryRev ∧
      result.queriesRev=s.queriesRev ∧
      (∀ i, i < 4 ∨ i=8 ∨ 15 < i → result.memory i=s.memory i) ∧
      result.elapsed ≤ s.elapsed+1000*(c.gateCount+k+1)*wordLength cap+s.outputBits.length := by
  obtain ⟨steps,r,hsteps,hr,hpc,hhalt,hout,hi,ha,hq,hist,hmem,hcost⟩ :=
    machineSteps_circuitOutput_prefix c (.halt::tail) o s gatePointer outputPointer cap
      hp hh hm hk hG hgp hop hgateBase houtBase hgateEnd houtEnd hwire hgateRAM houtRAM
  have hfinal : machineSteps (circuitOutputProgram tail) o (steps+1) s=some (haltResult r) := by
    rw [circuitOutputProgram,machineSteps_add,hr,Option.bind_some]
    exact machineSteps_halt circuitOutputPrefix tail o r (by simpa [circuitOutputPrefix_length] using hpc) hhalt
  refine ⟨steps+1,haltResult r,by omega,hfinal,machineRunFrom_of_steps _ _ _ _ _ hfinal rfl,
    ?_,rfl,hout,hi,ha,hq,hist,hmem,?_⟩
  · change r.pc+1=46
    omega
  · have hlen := congrArg List.length hout
    simp only [MachineState.outputBits,List.length_reverse,List.length_append] at hlen
    have hcode := c.encode_length_le cap (by omega) (by omega)
    have hK := wordLength_pos cap
    change r.elapsed+1+wordLength r.pc+wordLength (r.pc+1)+r.outputRev.length ≤ _
    rw [hpc,show wordLength 45=6 from rfl,show wordLength (45+1)=6 from rfl,hlen]
    change c.encode.length ≤ (12+8*c.gateCount+3*k)*wordLength cap at hcode
    simp only [MachineState.outputBits,List.length_reverse]
    nlinarith only [hcost,hcode,hK]

end Autoformalization.ReLUQuadrature
