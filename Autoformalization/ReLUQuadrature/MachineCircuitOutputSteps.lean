module

public import Autoformalization.ReLUQuadrature.MachineGateRecordsOutput
public import Autoformalization.ReLUQuadrature.MachineEmitWords
public import Autoformalization.ReLUQuadrature.MachineHalt
public import Autoformalization.ReLUQuadrature.MachineBlockExecution

/-! Literal circuit output layout, output-word representation and charged straight-line blocks. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

namespace BooleanCircuit

/-- Actual output-wire indices in the frozen circuit's output order. -/
def outputWords {m k : ℕ} (c : BooleanCircuit m k) : List ℕ :=
  List.ofFn fun i => (c.outputs i).val

theorem outputWords_length {m k : ℕ} (c : BooleanCircuit m k) : c.outputWords.length=k := by
  simp [outputWords]

theorem outputWords_encoding {m k : ℕ} (c : BooleanCircuit m k) :
    encodeList encodeNat c.outputWords=
      encodeList (fun i : Fin c.wires => encodeNat i.val) (List.ofFn c.outputs) := by
  have he : c.outputWords=(List.ofFn c.outputs).map Fin.val := by simp only [outputWords,List.map_ofFn,Function.comp_def]
  rw [he]
  simp only [encodeList,List.length_map,List.flatMap_map]

theorem outputWords_lt {m k : ℕ} (c : BooleanCircuit m k) (v : ℕ) (hv : v∈c.outputWords) :
    v<c.wires := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  exact (c.outputs i).isLt

end BooleanCircuit

theorem Gate.encode_length_le {n : ℕ} (g : Gate n) (cap : ℕ) (hn : n ≤ cap) :
    g.encode.length ≤ 8*wordLength cap := by
  have hw := wordLength_pos cap
  cases g with
  | fixed b => simp only [Gate.encode,List.length_cons,List.length_nil]; omega
  | not i =>
    have h := encodeNat_length_le_of_le (i.isLt.le.trans hn)
    simp only [Gate.encode,List.length_append,List.length_cons,List.length_nil]
    omega
  | and i j =>
    have hi := encodeNat_length_le_of_le (i.isLt.le.trans hn)
    have hj := encodeNat_length_le_of_le (j.isLt.le.trans hn)
    simp only [Gate.encode,List.length_append,List.length_cons,List.length_nil]
    omega

theorem GateChain.encode_length_le {m n : ℕ} (chain : GateChain m n) (cap : ℕ) (hn : n ≤ cap) :
    chain.encode.length ≤ 8*chain.gateCount*wordLength cap := by
  induction chain with
  | inputs => simp only [GateChain.encode,GateChain.gateCount,List.length_nil,Nat.mul_zero,Nat.zero_mul,le_refl]
  | @append n prior g ih =>
    have hc := ih (by omega)
    have hg := g.encode_length_le cap (by omega)
    simp only [GateChain.encode,GateChain.gateCount,List.length_append]
    nlinarith only [hc,hg]

theorem BooleanCircuit.encode_length_le {m k : ℕ} (c : BooleanCircuit m k) (cap : ℕ)
    (hk : k ≤ cap) (hw : c.wires ≤ cap) :
    c.encode.length ≤ (12+8*c.gateCount+3*k)*wordLength cap := by
  have hwire := c.chain.wireCount_eq
  have hm : m ≤ cap := by omega
  have hG : c.gateCount ≤ cap := by change c.chain.gateCount ≤ cap; omega
  have h1 := encodeNat_length_le_of_le hm
  have h2 := encodeNat_length_le_of_le hk
  have h3 := encodeNat_length_le_of_le hG
  have hchain := c.chain.encode_length_le cap hw
  have houtputs := encodeList_length_le encodeNat c.outputWords (3*wordLength cap)
    (fun v hv => encodeNat_length_le_of_le ((c.outputWords_lt v hv).le.trans hw))
  rw [c.outputWords_length] at houtputs
  have houtput : (encodeList encodeNat c.outputWords).length ≤ (3+3*k)*wordLength cap := by
    nlinarith only [houtputs,h2]
  rw [c.outputWords_encoding] at houtput
  unfold BooleanCircuit.encode
  simp only [List.length_append]
  change (encodeNat m).length+(encodeNat k).length+(encodeNat c.gateCount).length+
    c.chain.encode.length+_ ≤ _
  change c.chain.encode.length ≤ 8*c.gateCount*wordLength cap at hchain
  nlinarith only [h1,h2,h3,hchain,houtput]

def circuitOutputHeader : Program :=
  [.writeNatOutput 0,.writeNatOutput 1,.writeNatOutput 16,.copy 12 17,.copy 13 16]
def circuitOutputBridge : Program := [.copy 4 1,.copy 5 18]
def circuitOutputPrefix : Program := circuitOutputHeader++relocateProgram 5 gateRecordsOutputPrefix++
  circuitOutputBridge++relocateProgram 37 emitWordsPrefix
def circuitOutputProgram (tail : Program) : Program := circuitOutputPrefix++(.halt::tail)

theorem circuitOutputPrefix_length : circuitOutputPrefix.length=45 := by
  simp [circuitOutputPrefix,circuitOutputHeader,circuitOutputBridge,emitWordsPrefix]

def circuitOutputHeaderBytes (s : MachineState) : List Bool :=
  encodeNat (s.memory 0)++encodeNat (s.memory 1)++encodeNat (s.memory 16)
def circuitOutputHeaderCost (s : MachineState) : ℕ :=
  52+(encodeNat (s.memory 0)).length+(encodeNat (s.memory 1)).length+(encodeNat (s.memory 16)).length+
    wordLength (s.memory 0)+wordLength (s.memory 1)+2*wordLength (s.memory 16)+wordLength (s.memory 17)
def circuitOutputHeaderResult (s : MachineState) : MachineState :=
  { (s.write 12 (s.memory 17)).write 13 (s.memory 16) with
    pc:=5
    outputRev:=(circuitOutputHeaderBytes s).reverse++s.outputRev
    elapsed:=s.elapsed+circuitOutputHeaderCost s }

def circuitOutputBridgeCost (s : MachineState) : ℕ :=
  40+wordLength (s.memory 1)+wordLength (s.memory 18)
def circuitOutputBridgeResult (s : MachineState) : MachineState :=
  { (s.write 4 (s.memory 1)).write 5 (s.memory 18) with
    pc:=37,elapsed:=s.elapsed+circuitOutputBridgeCost s }

theorem machineSteps_circuitOutput_header (tail : Program) (o : Oracle) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) :
    machineSteps (circuitOutputHeader++tail) o 5 s=some (circuitOutputHeaderResult s) := by
  simp [circuitOutputHeader,circuitOutputHeaderResult,circuitOutputHeaderBytes,circuitOutputHeaderCost,
    machineSteps,machineStep,hp,hh,MachineState.write,instructionCost,Instruction.immediates,
    wordLength,List.reverse_append,List.append_assoc]
  omega

theorem machineSteps_circuitOutput_bridge (pre tail : Program) (hlen : pre.length=35)
    (o : Oracle) (s : MachineState) (hp : s.pc=35) (hh : s.halted=false) :
    machineSteps (pre++circuitOutputBridge++tail) o 2 s=some (circuitOutputBridgeResult s) := by
  simp [circuitOutputBridge,circuitOutputBridgeResult,circuitOutputBridgeCost,machineSteps,machineStep,
    hp,hh,MachineState.write,instructionCost,Instruction.immediates,wordLength,List.getElem?_append,hlen]
  omega

end Autoformalization.ReLUQuadrature
