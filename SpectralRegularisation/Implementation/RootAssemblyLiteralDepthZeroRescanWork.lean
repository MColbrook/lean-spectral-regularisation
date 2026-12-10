module

public import SpectralRegularisation.Implementation.RootAssemblyLiteralDepthZeroEntryWork
public import SpectralRegularisation.Implementation.RootAssemblyObservedPrefixJoinWork
public import SpectralRegularisation.Implementation.RootAssemblyLiteralIndividualStretchToChildWork
public import SpectralRegularisation.Implementation.RootIndividualRoundClassifiedStretchWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 17000
namespace NLARootDepthZero
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootRecurrentSelector
  NLARootGeneralGenerator NLAExternalUniformMatrixBackend NLARootTerminalContinuation
  NLARootTerminalCompact NLARootAssemblyPrivateArena NLARootAssemblyPrivateDescent NLAIndividualReferenceSelector
open scoped Matrix.Norms.L2Operator
attribute [local irreducible] individualStretch secondSelector scanAfterStretch selectProgram

/-- Actual depth-zero ordinary input through all consecutive individual updates.
Both the rescan before publication and the private copy used by a child call are exposed. -/
theorem literal_depth_zero_rescan {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C):
    ∃ (pre:Program) (K:ℝ),0<K ∧ ∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),2^20≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (p:Parameters) (dim:p.n=n) (base:CMatrix p.n) (j initTicks stretchTicks scanTicks:ℕ)
      (b r s raw phys:MachineState) (old:ℕ→ℝ),
      let elapsed:=initTicks+1+(stretchTicks+1+scanTicks)
      p.depth=0 ∧ p.delta=δ ∧ accelerated p ∧ RoundObservation p (cast (congrArg CMatrix dim.symm) A) base j b r s ∧
      RoundControls p b ∧ execute secondSelector scanTicks {b with pc:=0}=some s ∧ Halted secondSelector s ∧
      execute pre elapsed (initialState n A δ)=some raw ∧ Halted pre raw ∧ raw.memory=s.memory ∧ raw.indices=s.indices ∧
      execute (selectProgram pre) (6*NLALiteralInputCopy.length n+17+3*elapsed) (initialState n A δ)=some phys ∧
      Halted (selectProgram pre) phys ∧ Sim 0 (NLALiteralInputCopy.length n) old {s with pc:=0} {phys with pc:=0} ∧
      Clean 1 (NLALiteralInputCopy.length n) phys ∧
      ((s.indices 114016=0 ∧ s.indices 114013≤paperM p.n p.depth) ∨
       (s.indices 114016=2 ∧ paperM p.n p.depth<s.indices 114013 ∧ totalWeight r<p.n)) ∧
      (initTicks:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12+
        (4*squareWords n+12*compactEnd n+135:ℕ):=by
  obtain ⟨entry,K,hK,all⟩:=literal_depth_zero_entry
  let tail:=scanAfterStretch sch be
  let whole:=sequenceProgram entry tail
  refine ⟨whole,K,hK,?_⟩
  intro n A δ large normA pos half
  obtain ⟨p,dim,base,t,initial,dep,delta,ef,hf,stored,ctrl,_,cost⟩:=all n A δ (by omega) normA pos half
  subst n
  have accel:accelerated p:=⟨by rw [dep];decide,large⟩
  obtain ⟨u,k,v,b,r,s,_,cp,_,ev,hv,obs,et,out,_⟩:=individual_stretch_to_child sch hq be adopt accel stored ctrl
  obtain ⟨raw,phys,old,ex,hh,mem,ix,ep,hp,sim,clean⟩:=
    join_observed_prefix entry tail A δ t (u+1+v) (individualStretch sch be).length initial s ef hf et
      (scan_suffix_halted sch be s hv)
  have kind:(s.indices 114016=0 ∧ s.indices 114013≤paperM p.n p.depth) ∨
      (s.indices 114016=2 ∧ paperM p.n p.depth<s.indices 114013 ∧ totalWeight r<p.n):=by
    rcases classified_individual_exit obs accel out with ⟨flag,cap,_,_,_⟩|batch
    · exact Or.inl ⟨flag,cap⟩
    · exact Or.inr batch
  exact ⟨p,rfl,base,k,t,u,v,b,r,s,raw,phys,old,dep,delta,accel,obs,cp.controls,ev,hv,ex,hh,mem,ix,ep,hp,sim,
    clean,kind,cost⟩
end NLARootDepthZero
end
