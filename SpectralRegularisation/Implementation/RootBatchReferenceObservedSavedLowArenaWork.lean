module

public import SpectralRegularisation.Implementation.RootAssemblyMomentObservedSavedLowWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedLowTargetsArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentStoreLowFactorsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentLowStageReserveWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentObservedLowTargetPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAResolventTrueVectors NLARootGeneralCandidate NLARootBatch.ReferenceTransport
  NLARootBatch.Gather NLARootBatch.PrecisionGroups NLARootBatch.ReferencePrecision
  NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence
theorem observed_saved_low_space {p:Parameters} {A base:CMatrix p.n} {j r l d F G:ℕ} {b ready sel:MachineState}
    (obs:RoundObservation p A base j b ready sel) (flag:sel.indices 114016=2) (D:SourceData p.n r l)
    (mw:D.W₀=physicalW p.n b) (side:Bool) (z:Fin p.n→ℂ) (pick:Selected D z)
    (s:MachineState) (pc:s.pc=0) (dim:s.indices 180000=p.n) (cut:s.indices 185150=d) (hd:d≤p.n)
    (num:NumeratorInputs D G s) (live:G≤s.indices 31) (raw:AbsoluteAdjugateSources D z pick s):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    SourceView p.n levels D.X₀ D.W₀ D.eigenvals F s →
    ∃t f k origin,execute (observedSavedLow side) t s=some f ∧ Halted (observedSavedLow side) f ∧
      t≤observedLowPrice p.n p.L (numeratorWidth side r l) ∧ f.indices 31≤s.indices 31+lowTargetsAdded p.n d (numeratorWidth side r l) ∧ LowStoredAt D levels side d z pick k origin f ∧
      SourceView p.n levels D.X₀ D.W₀ D.eigenvals F f ∧ NumeratorInputs D G f ∧ AbsoluteAdjugateSources D z pick f ∧
      s.indices 31≤f.indices 31 ∧ (∀ x,x<s.indices 31 → f.memory x=s.memory x) ∧
      (∀ i∈lowStageFixedPorts,f.indices i=s.indices i) ∧
      (∀ i:ℕ, 186000 ≤ i → i < 186128 → f.indices i=s.indices i ∧ f.registers i=s.registers i) ∧
      (∀ j:ℕ,j≤4 → f.indices (lowSlotBase (!side)+j)=s.indices (lowSlotBase (!side)+j)):=by
  intro levels view
  obtain ⟨u,a,k,first,ha,price,space,data,grow,old,_,_,_⟩:=observed_low_price_and_arena obs flag D mw side z pick s pc dim cut hd num live raw view
  let c:MachineState:={a with pc:=0}
  have d0:LowFactorTargets D levels side d z pick k c:=⟨data.rank,data.storedRank,data.uLive,data.hLive,data.nodesLive,data.targetsEnd,data.nodes,data.factors⟩
  obtain ⟨second,hf,stored,mem,re,regs⟩:=reserve_low_result side (a:=c) rfl d0
  let f:=run (saveLowResult side) c
  let o:=relocateState (lowNumeratorTargetProgram side).length f
  have fm:o.memory=a.memory:=mem
  have protect(i:ℕ)(lo:i<187430):o.indices i=a.indices i:=regs i (by cases side <;> simp [lowSlotBase] <;> omega) (by omega)
  have ft:o.indices 31=a.indices 31:=protect _ (by decide)
  obtain ⟨v,n,rawA⟩:=factor_targets_source_transport side first grow old view num live raw
  have ports:=low_stage_frame side first
  have preserved(i:ℕ)(hi:i∈lowStageFixedPorts):o.indices i=s.indices i:=by
    have outside:i < 187430 ∨ 187449 < i:=by simp [lowStageFixedPorts] at hi;omega
    apply (regs i _ (by omega)).trans (ports.1 i hi)
    cases side <;>simp [lowSlotBase] <;>omega
  have outView:=v.transport (g:=o) (ft ▸ v.live) (fun x _=>congrFun fm x) (fun i hi=>protect i (by simp at hi;omega))
  have outNum:=n.transport (g:=o) (fun x _=>congrFun fm x) (fun i hi=>protect i (by simp at hi;omega))
  have absRaw:AbsoluteAdjugateSources D z pick o:=by
    refine ⟨(protect _ (by decide)).trans rawA.rightWidth,(protect _ (by decide)).trans rawA.leftWidth,?_,?_,?_,?_⟩
    · rw [protect _ (by decide),ft];exact rawA.rawR
    · rw [protect _ (by decide),ft];exact rawA.rawL
    · intro k i;rw [protect _ (by decide),fm];exact rawA.R k i
    · intro i k;rw [protect _ (by decide),fm];exact rawA.L i k
  refine ⟨_,o,k,c,execute_sequence _ _ _ _ _ _ _ first ha second,halted_sequence _ _ _ hf,?_,(ft ▸ space),?_,outView,outNum,absRaw,ft ▸ grow,?_,preserved,?_,?_⟩
  · change u+1+6≤observedLowPrice _ _ _;unfold observedLowPrice;omega
  · exact ⟨stored.data,stored.span,stored.unchanged,stored.rank,stored.u,stored.h,stored.poles,stored.targets⟩
  · intro x hx;exact (congrFun fm x).trans (old x hx)
  · intro i lo hi;exact ⟨(protect _ (by omega)).trans (ports.2.1 i lo hi).1,(congrFun re i).trans (ports.2.1 i lo hi).2⟩
  · intro i hi
    apply (regs _ ?_ ?_).trans (ports.2.2 _ ?_)
    all_goals cases side <;> simp [lowSlotBase] <;>omega
end NLARootBatch.MomentConstruction
end
