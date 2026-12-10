module

public import SpectralRegularisation.Implementation.RootBatchReferenceBothOriginalGroupsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceBothObservedThinSweepsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedOriginalGroupsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCompleteSweepPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.PrecisionGroups
  NLARootBatch.OccupiedGroups NLARootBatch.GroupDriver NLARootBatch.ReferencePrecision NLARootLocalStagePotential
  NLARootIndividualReference NLAIndividualReferenceSelector NLAResolventTrueVectors

/-- Both orientations use the same observed group order and retain the
original target labels. The first set of packed data survives the entire
second pass, including writes to the left descriptor arena. -/
theorem recurrent_thin_both_ports {p : Parameters} {r l F G j : ℕ} {A base : CMatrix p.n}
    {checkpoint ready selected : MachineState} (_obs : RoundObservation p A base j checkpoint ready selected)
    (_flag : selected.indices 114016=2) (D : SourceData p.n r l) (_matchW : D.W₀=physicalW p.n checkpoint)
    (s : MachineState) (pc : s.pc=0) :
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
    ∃ (u v : ℕ) (mid f : MachineState),
      execute (thinSweepProgram false) u s=some mid ∧ Halted (thinSweepProgram false) mid ∧
      execute bothThinSweeps (u+1+v) s=some f ∧ Halted bothThinSweeps f ∧
      u≤(∑i∈Finset.range N,thinPriceAt D false levels i)+2*N+4 ∧ v≤(∑i∈Finset.range N,thinPriceAt D true levels i)+2*N+4 ∧
      s.indices 31≤f.indices 31 ∧ (∀i∈staticSweepPorts,f.indices i=s.indices i) ∧
      (∀ left (g : Fin N),OriginalReadableThin left D levels ((if left then L else R)+21*g.val)
        (runStart lev g) (groupSize lev g) (2^groupLevel lev g) high (f.indices 31) f.memory) ∧
      (∀ x,x<s.indices 31 → (∀ (left : Bool) (g : Fin N) i,isThinOffset i → x≠(if left then L else R)+21*g.val+i) →
        f.memory x=s.memory x) := by
  intro levels lev N original R L high dim count FS GS dir order area fresh view raw groups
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
  change ∀ x,x<entry.indices 31 → (∀ k : Fin N,∀ i,isThinOffset i → x≠entry.indices (descriptorBasePort true)+21*k.val+i) →
    moved.memory x=entry.memory x at frameL
  rw [leftPtr] at frameL
  have rightLow (k : Fin N) (i : ℕ) (hi : isThinOffset i) : R+21*k.val+i<L:=by
    have below:=thin_offset_lt hi;have h:=k.isLt;omega
  refine ⟨_,_,mid,_,runR,stopR,both,lastStop,Nat.add_le_add_right (Nat.add_le_add_right clockR (2*N)) 4,Nat.add_le_add_right (Nat.add_le_add_right clockL (2*N)) 4,growR.trans growL,(fun i hi=>(thin_sweep_preserves_ports true runL i hi).trans (ix i hi)),?_,?_⟩
  · intro left k;cases left
    · apply (dataR k).transport growL
      · intro i hi;have low:=rightLow k i hi
        have bound : L≤high:=by omega
        apply frameL _ (show R+21*k.val+i<entry.indices 31 from low.trans_le (bound.trans (fresh.trans growR)))
        intro other u _;change R+21*k.val+i≠L+21*other.val+u;omega
      · intro x lo hx;apply frameL x hx
        intro g i hi;have off:=thin_offset_lt hi;have lim:=g.isLt;omega
    · change OriginalReadableThin _ _ _ _ _ _ _ _ (moved.indices 31) moved.memory
      rw [←leftPtr,←upper];exact dataL k
  · intro x hx bothOther
    exact (frameL x (hx.trans_le growR) (bothOther true)).trans (frameR x hx (bothOther false))
end NLARootBatch.ReferenceTransport
end
