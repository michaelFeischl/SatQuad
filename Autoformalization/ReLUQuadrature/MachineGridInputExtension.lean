module

public import Autoformalization.ReLUQuadrature.MachineGridInputExtensionMemory
public import Autoformalization.ReLUQuadrature.GridInputExtensionRecords

/-! Actual fixed-program generation of the source grid-input circuit and its output wire table. -/

@[expose] public section
namespace Autoformalization.ReLUQuadrature

/-- Emit the false gate and fill its leading-zero references through actual instructions. -/
theorem machineSteps_gridInputExtension_prepare (tail : Program) (oracle : Oracle) (s : MachineState)
    (cap : ℕ) (hp : s.pc=0) (hh : s.halted=false) (hmb : s.memory 0≤s.memory 20) (hNC : s.memory 8+1≤cap)
    (hO : 32≤s.memory 5) (hG : 32≤s.memory 12)
    (hOG : s.memory 5+s.memory 20≤s.memory 12) (hGC : s.memory 12+3≤cap) :
    ∃ ea ef, machineSteps (gridInputExtensionPrefix++tail) oracle (5*(s.memory 20-s.memory 0)+20) s=
      some (gridInputExtensionReadyState s ea ef) ∧
      (gridInputExtensionReadyState s ea ef).elapsed≤s.elapsed+1000*(s.memory 20+1)*wordLength cap := by
  let setup := gridInputExtensionSetupResult s
  have hs := machineSteps_gridInputExtension_setup tail oracle s hp hh
  let localAppend := {setup with pc:=0}
  have happ := machineSteps_appendGate_from_state [] oracle localAppend rfl hh rfl
    (by simpa [localAppend,setup,gridInputExtensionSetupResult,MachineState.write] using hG)
  simp only [List.append_nil] at happ
  change machineSteps appendGatePrefix oracle 7 localAppend=
    some (appendGateResult localAppend (s.memory 8) (s.memory 12) ⟨0,0,0⟩) at happ
  obtain ⟨ea,ha,haCost⟩ := machineSteps_relocate gridInputExtensionSetup appendGatePrefix
    (gridInputExtensionFillSetup++relocateProgram 16 fillPrefix++gridInputExtensionRangeSetup++relocateProgram 24 rangeFillPrefix++tail)
    6 rfl oracle 7 localAppend _ happ setup.elapsed
  have hentry : localAppend.relocate 6 setup.elapsed=setup := rfl
  rw [hentry] at ha
  change machineSteps _ oracle 7 setup=some (gridInputExtensionAppendState s ea) at ha
  have haRun : machineSteps (gridInputExtensionPrefix++tail) oracle 7 setup=some (gridInputExtensionAppendState s ea) := by
    simpa only [gridInputExtensionPrefix,gridInputExtensionBeforeRange,gridInputExtensionBeforeFill,List.append_assoc] using ha
  let app := gridInputExtensionAppendState s ea
  have ac := gridInputExtensionAppend_controls s ea hG
  change app.memory 0=s.memory 0 ∧ app.memory 16=s.memory 5 ∧ app.memory 20=s.memory 20 ∧
    app.memory 8=s.memory 8+1 ∧ app.memory 12=s.memory 12+3 ∧ app.memory 17=s.memory 8 at ac
  have hprep := machineSteps_gridInputExtension_fillSetup tail oracle app rfl rfl
  let fillStart := gridInputExtensionFillSetupResult app
  have f4 : fillStart.memory 4=s.memory 20-s.memory 0 := by simp [fillStart,gridInputExtensionFillSetupResult,MachineState.write,ac.1,ac.2.2.1]
  have f5 : fillStart.memory 5=s.memory 5 := by simp [fillStart,gridInputExtensionFillSetupResult,MachineState.write,ac.2.1]
  have f6 : fillStart.memory 6=s.memory 8 := by simp [fillStart,gridInputExtensionFillSetupResult,MachineState.write,ac.2.2.2.2.2]
  let localFill := {fillStart with pc:=0}
  have hfentry : fillEntry localFill (s.memory 20-s.memory 0) (s.memory 5) (s.memory 8)=localFill := by
    rw [←f4,←f5,←f6]
    exact fillEntry_eq_self localFill rfl rfl
  obtain ⟨el,hfill,hfillCost⟩ := machineSteps_fill [] oracle localFill (s.memory 20-s.memory 0)
    (s.memory 5) (s.memory 8) cap hO (by omega) (by omega)
  rw [hfentry] at hfill
  simp only [List.append_nil] at hfill
  obtain ⟨ef,hfr,hfrCost⟩ := machineSteps_relocate gridInputExtensionBeforeFill fillPrefix
    (gridInputExtensionRangeSetup++relocateProgram 24 rangeFillPrefix++tail) 16 gridInputExtensionBeforeFill_length
    oracle (5*(s.memory 20-s.memory 0)+2) localFill _ hfill fillStart.elapsed
  have hfentry' : localFill.relocate 16 fillStart.elapsed=fillStart := rfl
  rw [hfentry'] at hfr
  change machineSteps _ oracle (5*(s.memory 20-s.memory 0)+2) fillStart=some (gridInputExtensionFilledState s ea ef) at hfr
  have hfRun : machineSteps (gridInputExtensionPrefix++tail) oracle (5*(s.memory 20-s.memory 0)+2) fillStart=
      some (gridInputExtensionFilledState s ea ef) := by
    simpa only [gridInputExtensionPrefix,gridInputExtensionBeforeRange,List.append_assoc] using hfr
  have hrprep := machineSteps_gridInputExtension_rangeSetup tail oracle (gridInputExtensionFilledState s ea ef) rfl rfl
  refine ⟨ea,ef,?_,?_⟩
  · rw [show 5*(s.memory 20-s.memory 0)+20=6+(7+(3+((5*(s.memory 20-s.memory 0)+2)+2))) by omega,
      machineSteps_add,hs,Option.bind_some,machineSteps_add,haRun,Option.bind_some,
      machineSteps_add,hprep,Option.bind_some,machineSteps_add,hfRun,Option.bind_some]
    exact hrprep
  · have hW := wordLength_pos cap
    have hm := wordLength_mono (show s.memory 0≤cap by omega)
    have hN := wordLength_mono (show s.memory 8≤cap by omega)
    have hB := wordLength_mono (show s.memory 20≤cap by omega)
    have hOw := wordLength_mono (show s.memory 5≤cap by omega)
    have hsetup : setup.elapsed≤s.elapsed+77*wordLength cap := by
      change s.elapsed+75+wordLength (s.memory 8)+wordLength (s.memory 5)≤_
      omega
    have hac := appendGateCost_le (s.memory 8) (s.memory 12) ⟨0,0,0⟩ cap
      (by omega) (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    change ea+setup.elapsed≤setup.elapsed+(setup.elapsed+appendGateCost _ _ _)+7*(3*wordLength 6) at haCost
    rw [show wordLength 6=3 from rfl] at haCost
    have heacost : ea≤setup.elapsed+129*wordLength cap+63 := by omega
    have hpCost : fillStart.elapsed≤ea+60*wordLength cap := by
      change ea+gridInputExtensionFillSetupCost app≤_
      simp only [gridInputExtensionFillSetupCost,ac.1,ac.2.1,ac.2.2.1,ac.2.2.2.2.2]
      omega
    change ef+fillStart.elapsed≤fillStart.elapsed+el+(5*(s.memory 20-s.memory 0)+2)*(3*wordLength 16) at hfrCost
    change el≤fillStart.elapsed+100*(s.memory 20-s.memory 0+1)*wordLength cap at hfillCost
    rw [show wordLength 16=5 from rfl] at hfrCost
    have hrCost : (gridInputExtensionReadyState s ea ef).elapsed≤ef+33*wordLength cap := by
      change ef+32+wordLength ((gridInputExtensionFilledState s ea ef).memory 0)≤_
      rw [gridInputExtensionFilled_memory _ _ _ _ (by decide),storeWordsMemory_outside _ _ _ _ (Or.inl (by omega)),ac.1]
      omega
    have hpad := Nat.sub_le (s.memory 20) (s.memory 0)
    nlinarith only [hsetup,heacost,hpCost,hfillCost,hfrCost,hrCost,hpad,hW]

structure GridInputExtensionPost (before after : MachineState) (m B N O G : ℕ) : Prop where
  pc_eq : after.pc=31
  halted_eq : after.halted=false
  wire_eq : after.memory 8=N+1
  pointer_eq : after.memory 12=G+3
  table_end_eq : after.memory 5=O+B
  records_eq : ∀ i : Fin 3, after.memory (G+i.val)=0
  outputs_eq : ∀ i : Fin B, after.memory (O+i.val)=if i.val<B-m then N else i.val-(B-m)
  input_eq : after.input=before.input
  answer_eq : after.answer=before.answer
  output_eq : after.outputRev=before.outputRev
  query_eq : after.queryRev=before.queryRev
  history_eq : after.queriesRev=before.queriesRev
  memory_eq : ∀ a, a ∉ gridInputExtensionScratch → (a<G ∨ G+3≤a) → (a<O ∨ O+B≤a) → after.memory a=before.memory a

/-- Generate every output reference from headers, without assuming any input wire table. -/
theorem machineSteps_gridInputExtension (tail : Program) (oracle : Oracle)
    (m B N O G cap : ℕ) (hmb : m≤B) (s : MachineState)
    (hp : s.pc=0) (hh : s.halted=false) (h0 : s.memory 0=m) (h20 : s.memory 20=B)
    (h8 : s.memory 8=N) (h5 : s.memory 5=O) (h12 : s.memory 12=G)
    (hO : 32≤O) (hG : 32≤G) (hOG : O+B≤G) (hGC : G+3≤cap) (hNC : N+1≤cap) :
    ∃ result, machineSteps (gridInputExtensionPrefix++tail) oracle (5*(B-m)+6*m+22) s=some result ∧
      GridInputExtensionPost s result m B N O G ∧ result.elapsed≤s.elapsed+2000*(B+1)*wordLength cap := by
  obtain ⟨ea,ef,hprep,hprepCost⟩ := machineSteps_gridInputExtension_prepare tail oracle s cap hp hh
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [h0,h20] at hprep hprepCost
  let ready := gridInputExtensionReadyState s ea ef
  have rc := gridInputExtensionReady_controls s ea ef (by omega) (by omega)
  simp only [h0,h20,h8,h5,h12] at rc
  let localRange := {ready with pc:=0}
  obtain ⟨r,hr,rpc,rhh,r4,r5,r6,r7,rcells,rframe,ri,ra,ro,rq,rhist,rcost⟩ :=
    machineSteps_rangeFill [] oracle localRange m (O+(B-m)) 0 cap rfl rc.2.1
      rc.2.2.1 rc.2.2.2.1 rc.2.2.2.2.1 (by omega) (by omega) (by omega)
  simp only [List.append_nil] at hr
  obtain ⟨e,he,hcost⟩ := machineSteps_relocate gridInputExtensionBeforeRange rangeFillPrefix tail 24
    gridInputExtensionBeforeRange_length oracle (6*m+2) localRange r hr ready.elapsed
  have hentry : localRange.relocate 24 ready.elapsed=ready := rfl
  rw [hentry] at he
  let result := r.relocate 24 e
  have hm (a : ℕ) (ha : a ∉ gridInputExtensionScratch) (hrec : a<G ∨ G+3≤a) (hout : a<O ∨ O+B≤a) :
      result.memory a=s.memory a := by
    have hreg : a<4 ∨ 7<a := by
      simp only [gridInputExtensionScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at ha
      omega
    change r.memory a=_
    rw [rframe a hreg (by omega)]
    exact gridInputExtensionReady_outside s ea ef a ha (by rw [h5,h20,h0]; omega) (by simpa only [h12] using hrec)
  refine ⟨result,?_,?_,?_⟩
  · rw [show 5*(B-m)+6*m+22=(5*(B-m)+20)+(6*m+2) by omega,machineSteps_add,hprep,Option.bind_some]
    exact he
  · have streams := gridInputExtensionReady_streams s ea ef
    refine ⟨?_,rhh,?_,?_,?_,?_,?_,ri.trans streams.1,ra.trans streams.2.1,
      ro.trans streams.2.2.1,rq.trans streams.2.2.2.1,rhist.trans streams.2.2.2.2,hm⟩
    · change 24+r.pc=31; rw [rpc]
    · change r.memory 8=_; rw [rframe 8 (by omega) (Or.inl (by omega))]; exact rc.2.2.2.2.2.1
    · change r.memory 12=_; rw [rframe 12 (by omega) (Or.inl (by omega))]; exact rc.2.2.2.2.2.2
    · change r.memory 5=_; rw [r5]; omega
    · intro i
      change r.memory (G+i.val)=0
      rw [rframe _ (Or.inr (by omega)) (Or.inr (by omega))]
      have hrec := gridInputExtensionReady_record s ea ef (by omega) (by omega) i
      simpa only [h12] using hrec
    · intro i
      change r.memory (O+i.val)=_
      by_cases hi : i.val<B-m
      · rw [ite_eq_left hi,rframe _ (Or.inr (by omega)) (Or.inl (by omega))]
        have hpad := gridInputExtensionReady_padding s ea ef (by omega) ⟨i.val,by omega⟩
        simpa only [h5,h8] using hpad
      · rw [ite_eq_right hi]
        have hj : i.val-(B-m)<m := by omega
        have hcell := rcells ⟨i.val-(B-m),hj⟩
        have haddr : O+(B-m)+(i.val-(B-m))=O+i.val := by omega
        simpa only [haddr,Nat.zero_add] using hcell
  · change e≤_
    change e+ready.elapsed≤ready.elapsed+r.elapsed+(6*m+2)*(3*wordLength 24) at hcost
    change r.elapsed≤ready.elapsed+150*(m+1)*wordLength cap at rcost
    change ready.elapsed≤s.elapsed+1000*(B+1)*wordLength cap at hprepCost
    rw [show wordLength 24=5 from rfl] at hcost
    have hw := wordLength_pos cap
    nlinarith only [hprepCost,rcost,hcost,hmb,hw]


/-- The actual appended record and physical ports are exactly the original source circuit's splice. -/
theorem machineSteps_gridInputExtension_zeroPad {P N : ℕ} (base : GateChain P N)
    (tail : Program) (oracle : Oracle) (m B O G cap : ℕ) (hmb : m≤B) (hmN : m≤N)
    (s : MachineState) (hp : s.pc=0) (hh : s.halted=false)
    (h0 : s.memory 0=m) (h20 : s.memory 20=B) (h8 : s.memory 8=N)
    (h5 : s.memory 5=O) (h12 : s.memory 12=G)
    (hO : 32≤O) (hG : 32≤G) (hOG : O+B≤G) (hGC : G+3≤cap) (hNC : N+1≤cap) :
    ∃ result, machineSteps (gridInputExtensionPrefix++tail) oracle (5*(B-m)+6*m+22) s=some result ∧
      GridInputExtensionPost s result m B N O G ∧ result.elapsed≤s.elapsed+2000*(B+1)*wordLength cap ∧
      (base.splice (BooleanCircuit.zeroPad m B hmb).chain (gridInputWiring m N hmN)).1.ramWords=
        base.ramWords++List.ofFn (fun i : Fin 3 => result.memory (G+i.val)) ∧
      (∀ i : Fin B, result.memory (O+i.val)=
        ((base.splice (BooleanCircuit.zeroPad m B hmb).chain (gridInputWiring m N hmN)).2
          ((BooleanCircuit.zeroPad m B hmb).outputs i)).val) := by
  obtain ⟨r,hr,post,hcost⟩ := machineSteps_gridInputExtension tail oracle m B N O G cap hmb s
    hp hh h0 h20 h8 h5 h12 hO hG hOG hGC hNC
  refine ⟨r,hr,post,hcost,?_,?_⟩
  · rw [GateChain.splice_zeroPad_ramWords]
    simp only [post.records_eq]
    rfl
  · intro i
    rw [post.outputs_eq,GateChain.splice_zeroPad_initial_output]

/-- The source network width supplies padding; the existing circuit may include threshold primary inputs. -/
theorem machineSteps_gridInputExtension_network {P N : ℕ} (base : GateChain P N)
    (tail : Program) (oracle : Oracle) (Φ : Network) (m O G cap : ℕ) (hmN : m≤N)
    (s : MachineState) (hp : s.pc=0) (hh : s.halted=false)
    (h0 : s.memory 0=m) (h20 : s.memory 20=Φ.B m) (h8 : s.memory 8=N)
    (h5 : s.memory 5=O) (h12 : s.memory 12=G)
    (hO : 32≤O) (hG : 32≤G) (hOG : O+Φ.B m≤G) (hGC : G+3≤cap) (hNC : N+1≤cap) :
    ∃ result, machineSteps (gridInputExtensionPrefix++tail) oracle (5*(Φ.B m-m)+6*m+22) s=some result ∧
      GridInputExtensionPost s result m (Φ.B m) N O G ∧ result.elapsed≤s.elapsed+2000*(Φ.B m+1)*wordLength cap ∧
      (base.splice (Φ.gridInputCircuit m).chain (gridInputWiring m N hmN)).1.ramWords=
        base.ramWords++List.ofFn (fun i : Fin 3 => result.memory (G+i.val)) ∧
      (∀ i : Fin (Φ.B m), result.memory (O+i.val)=
        ((base.splice (Φ.gridInputCircuit m).chain (gridInputWiring m N hmN)).2
          ((Φ.gridInputCircuit m).outputs i)).val) := by
  exact machineSteps_gridInputExtension_zeroPad base tail oracle m (Φ.B m) O G cap
    (by have := Φ.input_width_le_B m; omega) hmN s hp hh h0 h20 h8 h5 h12 hO hG hOG hGC hNC

end Autoformalization.ReLUQuadrature
