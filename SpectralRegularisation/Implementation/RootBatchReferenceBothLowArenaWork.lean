module

public import SpectralRegularisation.Implementation.RootAssemblyMomentBothLowTargetFamiliesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedSavedLowArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentObservedSavedLowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAResolventTrueVectors NLARootGeneralCandidate NLARootBatch.ReferenceTransport
  NLARootBatch.Gather NLARootBatch.PrecisionGroups NLARootBatch.ReferencePrecision
  NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence
theorem observed_both_low_space {p:Parameters} {A base:CMatrix p.n} {j r l d F G:ℕ} {b ready sel:MachineState}
    (obs:RoundObservation p A base j b ready sel) (flag:sel.indices 114016=2) (D:SourceData p.n r l)
    (mw:D.W₀=physicalW p.n b) (z:Fin p.n→ℂ) (pick:Selected D z)
    (s:MachineState) (pc:s.pc=0) (dim:s.indices 180000=p.n) (cut:s.indices 185150=d) (hd:d≤p.n)
    (num:NumeratorInputs D G s) (live:G≤s.indices 31) (raw:AbsoluteAdjugateSources D z pick s):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    SourceView p.n levels D.X₀ D.W₀ D.eigenvals F s →
    ∃ (t:ℕ) (f:MachineState) (rank:Bool→ℕ) (origin:Bool→MachineState),
      execute bothLowTargetFamilies t s=some f ∧ Halted bothLowTargetFamilies f ∧
      t≤observedLowPrice p.n p.L r+observedLowPrice p.n p.L l+1 ∧
      f.indices 31≤s.indices 31+lowTargetsAdded p.n d r+lowTargetsAdded p.n d l ∧
      (∀ side,LowStoredAt D levels side d z pick (rank side) (origin side) f) ∧
      SourceView p.n levels D.X₀ D.W₀ D.eigenvals F f ∧ NumeratorInputs D G f ∧ AbsoluteAdjugateSources D z pick f ∧
      s.indices 31≤f.indices 31 ∧ (∀ x,x<s.indices 31 → f.memory x=s.memory x) ∧
      (∀ i∈lowStageFixedPorts,f.indices i=s.indices i) ∧
      (∀ i:ℕ, 186000 ≤ i → i < 186128 → f.indices i=s.indices i ∧ f.registers i=s.registers i):=by
  intro levels view
  obtain ⟨u,a,kr,ar,first,ha,cb1,sp1,right,v,n,rawA,grow,old,ix,safe,_⟩:=
    observed_saved_low_space obs flag D mw false z pick s pc dim cut hd num live raw view
  let c:MachineState:={a with pc:=0}
  have v2:SourceView p.n levels D.X₀ D.W₀ D.eigenvals F c:=v.transport v.live (fun _ _=>rfl) (fun _ _=>rfl)
  have n2:NumeratorInputs D G c:=n.transport (fun _ _=>rfl) (fun _ _=>rfl)
  have r2:AbsoluteAdjugateSources D z pick c:=⟨rawA.rightWidth,rawA.leftWidth,rawA.rawR,rawA.rawL,rawA.R,rawA.L⟩
  obtain ⟨w,g,kl,al,second,hg,cb2,sp2,left,v3,n3,rawG,grow2,old2,ix2,safe2,keepR⟩:=
    observed_saved_low_space obs flag D mw true z pick c rfl ((ix _ (by decide)).trans dim) ((ix _ (by decide)).trans cut)
      hd n2 (live.trans grow) r2 v2
  let f:=relocateState (observedSavedLow false).length g
  have secondRight:LowStoredAt D levels false d z pick kr ar f:=right.transport (f:=f) grow2 old2 keepR
  have secondLeft:LowStoredAt D levels true d z pick kl al f:=left.transport (f:=f) le_rfl (fun _ _=>rfl) (fun _ _=>rfl)
  refine ⟨_,f,(fun side=>if side then kl else kr),(fun side=>if side then al else ar),
    execute_sequence _ _ _ _ _ _ _ first ha second,halted_sequence _ _ _ hg,?_,?_,?_,
    v3.transport v3.live (fun _ _=>rfl) (fun _ _=>rfl),n3.transport (fun _ _=>rfl) (fun _ _=>rfl),
    ⟨rawG.rightWidth,rawG.leftWidth,rawG.rawR,rawG.rawL,rawG.R,rawG.L⟩,grow.trans grow2,?_,?_,?_⟩
  · change u≤observedLowPrice p.n p.L r at cb1;change w≤observedLowPrice p.n p.L l at cb2
    change u+1+w≤_;omega
  · change g.indices 31≤_
    change a.indices 31≤s.indices 31+lowTargetsAdded p.n d r at sp1
    change g.indices 31≤a.indices 31+lowTargetsAdded p.n d l at sp2
    omega
  · intro side;cases side
    · exact secondRight
    · exact secondLeft
  · intro x hx;exact (old2 _ (hx.trans_le grow)).trans (old x hx)
  · intro i hi;exact (ix2 i hi).trans (ix i hi)
  · intro i lo hi;exact ⟨(safe2 i lo hi).1.trans (safe i lo hi).1,(safe2 i lo hi).2.trans (safe i lo hi).2⟩
end NLARootBatch.MomentConstruction
end
