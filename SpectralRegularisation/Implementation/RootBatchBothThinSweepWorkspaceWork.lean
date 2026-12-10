module

public import SpectralRegularisation.Implementation.RootBatchCompleteThinSweepWorkspaceWork
public import SpectralRegularisation.Implementation.RootBatchRecurrentThinSetupPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.PrecisionGroups
  NLARootBatch.OccupiedGroups NLARootBatch.GroupDriver NLARootBatch.ReferencePrecision NLARootLocalStagePotential
  NLARootIndividualReference NLAIndividualReferenceSelector NLAResolventTrueVectors

theorem both_updated_thin_workspace {p : Parameters} {r l F G j : ℕ} {A base : CMatrix p.n}
    {checkpoint ready selected : MachineState} (_obs : RoundObservation p A base j checkpoint ready selected)
    (_flag : selected.indices 114016=2) (D : SourceData p.n r l) (_matchW : D.W₀=physicalW p.n checkpoint)
    (s : MachineState) (pc : s.pc=0) (rs:r≤p.n) (ls:l≤p.n) :
    let levels:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel levels
    let N:=groupCount lev
    let original:=s.indices 180013
    let R:=s.indices 183040
    let L:=s.indices 183041
    let high:=s.indices 183049
    s.indices 178100=p.n → s.indices 180012=N →
    F≤R → G≤R → original+5*N≤R → R+21*N≤L → L+21*N≤high → high≤s.indices 31 →
    SourceView p.n levels D.X₀ D.W₀ D.eigenvals F s → NumeratorInputs D G s →
    (∀ k,StoredRun lev original k s.memory) →
    ∀{t f},execute bothThinSweeps t s=some f → Halted bothThinSweeps f →
      f.indices 31≤s.indices 31+2*(N*(200*(p.n+1)^2)) := by
  intro levels lev N original R L high dim count FS GS dir order area fresh view raw groups total f run0 halt0
  have RL : R≤L:=by omega
  have rh : R+21*N≤high:=by omega
  obtain ⟨rt,lastR,_,_,runR,stopR,_,_,stateR,growR,frameR,dataR,clockR⟩:=
    install_original_thin_groups D ready false s pc dim count FS GS dir rh fresh view raw groups
  let mid:=countedExit (constructThinGroup false) lastR
  let entry:MachineState:={mid with pc:=0}
  have keep:=thin_sweep_preserves_ports false runR
  have ix (k : ℕ) (hk : k∈staticSweepPorts):entry.indices k=s.indices k:=keep k hk
  have leftPtr : entry.indices (descriptorBasePort true)=L:=ix _ (by decide)
  have basePtr : entry.indices 180013=original:=ix _ (by decide)
  have upper : entry.indices 183049=high:=ix _ (by decide)
  have eg:∀ g,StoredRun lev (entry.indices 180013) g entry.memory:=basePtr ▸ stateR.directory
  have readyR:=stateR.after_pc_counter (f:=entry) rfl (fun _ _ _=>rfl)
  obtain ⟨ltime,lastL,_,_,runL,stopL,_,_,_,growL,frameL,dataL,clockL⟩:=
    install_original_thin_groups D ready true entry rfl ((ix _ (by decide)).trans dim)
      ((ix _ (by decide)).trans count) (leftPtr ▸ FS.trans RL) (leftPtr ▸ GS.trans RL)
      (by rw [basePtr,leftPtr];exact dir.trans RL) (by rw [upper,leftPtr];exact area)
      (upper ▸ fresh.trans growR) readyR.view readyR.numerators eg
  let moved:=countedExit (constructThinGroup true) lastL
  have both:=execute_sequence _ _ _ _ _ _ _ runR stopR runL
  have lastStop:=halted_sequence (thinSweepProgram false) (thinSweepProgram true) moved stopL
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ run0 both halt0 lastStop).2
  have right:=complete_thin_sweep_workspace D ready false rs s pc dim count FS GS dir rh fresh view raw groups runR stopR
  have left:=complete_thin_sweep_workspace D ready true ls entry rfl ((ix _ (by decide)).trans dim)
    ((ix _ (by decide)).trans count) (leftPtr ▸ FS.trans RL) (leftPtr ▸ GS.trans RL)
    (by rw [basePtr,leftPtr];exact dir.trans RL) (by rw [upper,leftPtr];exact area)
    (upper ▸ fresh.trans growR) readyR.view readyR.numerators eg runL stopL
  change mid.indices 31≤s.indices 31+N*(200*(p.n+1)^2) at right
  change moved.indices 31≤mid.indices 31+N*(200*(p.n+1)^2) at left
  rw [eq];change moved.indices 31≤_
  omega
end NLARootBatch.ReferenceTransport
end
