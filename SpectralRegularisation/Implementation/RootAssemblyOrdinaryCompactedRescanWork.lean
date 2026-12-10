module

public import SpectralRegularisation.Implementation.RootAssemblyCompactedScanPriceWork
public import SpectralRegularisation.Implementation.RootAssemblyJoinedRawScanWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootDepthZero
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootRecurrentSelector NLARootTerminalContinuation NLARootTerminalCompact NLARootGeneralGenerator
  NLAExternalUniformMatrixBackend NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence
  NLARootAssemblyPrivateArena NLARootAssemblyPrivateDescent NLARootCubicMainLogRate NLARootGlobalExponentBudget
open scoped Matrix.Norms.L2Operator
attribute [local irreducible] compactedIndividualStretch secondSelector compactedScan selectProgram

/-- The actual depth-zero or depth-one Challenge input is initialized, run
through the compacted bounded individual loop and rescanned. The prefix's cost
is cubic in the original dimension with exponent 12 on log(n/delta). The
equivalent protected trace is available to the actual child-publication code. -/
theorem ordinary_compacted_rescan (depth:ℕ) (mode:depth≤1) {q R:ℕ}
    (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q) (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C):
    ∃ (pre:Program) (K:ℝ),0<K ∧ ∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),2^20≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (p:Parameters) (dim:p.n=n) (base:CMatrix p.n) (j t v:ℕ) (b r s raw phys:MachineState) (old:ℕ→ℝ),
      p.depth=depth ∧ p.delta=δ ∧ accelerated p ∧ (p.L:ℝ)≤logBudget ((n:ℝ)/δ) ∧ j<200*n*p.L ∧
      RoundObservation p (cast (congrArg CMatrix dim.symm) A) base j b r s ∧ RoundControls p b ∧
      execute secondSelector v {b with pc:=0}=some s ∧ Halted secondSelector s ∧
      execute pre t (initialState n A δ)=some raw ∧ Halted pre raw ∧ ({raw with pc:=0}:MachineState)={s with pc:=0} ∧
      (t:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 ∧
      execute (selectProgram pre) (6*NLALiteralInputCopy.length n+17+3*t) (initialState n A δ)=some phys ∧
      Halted (selectProgram pre) phys ∧ Sim 0 (NLALiteralInputCopy.length n) old {s with pc:=0} {phys with pc:=0} ∧
      Clean 1 (NLALiteralInputCopy.length n) phys ∧
      ((s.indices 114016=0 ∧ s.indices 114013≤paperM p.n p.depth) ∨
       (s.indices 114016=2 ∧ paperM p.n p.depth<s.indices 114013 ∧ totalWeight r<p.n)):=by
  obtain ⟨entry,K,hK,all⟩:=ordinary_accelerated_seed depth mode
  let J:=mainLogCoefficient (individualStretchCoefficient q R be C+3000001) 12
  let H:=mainLogCoefficient 20000 12
  have hJ:0<J:=main_log_coefficient_positive _ _ (by have :=individual_stretch_coefficient_positive q R be C;positivity)
  have hH:0<H:=main_log_coefficient_positive _ _ (by norm_num)
  let tail:=compactedScan sch be
  refine ⟨sequenceProgram entry tail,K+J+H,by positivity,?_⟩
  intro n A δ large normA pos half
  obtain ⟨p,dim,base,t,start,dp,dt,ef,hf,st,cc,lay,level,initCost⟩:=all n A δ large normA pos half
  subst n
  subst δ
  have acc:accelerated p:=⟨by rw [dp];omega,large⟩
  obtain ⟨u,j,v,b,r,s,cp,scan,hh,obs,run,done,kind,_,count,price⟩:=compacted_scan_return sch hq be adopt acc st cc
  obtain ⟨raw,phys,old,ex,hx,same,ep,hp,sim,clean⟩:=join_observed_prefix_full_state entry tail A p.delta t (u+1+v)
      (compactedIndividualStretch sch be).length start s ef hf run done
  have unit:(1:ℝ)≤H*(p.n:ℝ)^3*(Real.log ((p.n:ℝ)/p.delta))^12:=by
    exact le_trans (by exact_mod_cast (show 1≤rootSeedTariff p.n p.L by unfold rootSeedTariff;omega)) (seed_tariff_cubic p)
  have billed:((t+1+(u+1+v):ℕ):ℝ)≤(K+J+H)*(p.n:ℝ)^3*(Real.log ((p.n:ℝ)/p.delta))^12:=by
    change ((u+1+v:ℕ):ℝ)≤J*(p.n:ℝ)^3*(Real.log ((p.n:ℝ)/p.delta))^12 at price
    push_cast at price ⊢
    linarith only [initCost,price,unit]
  exact ⟨p,rfl,base,j,_,v,b,r,s,raw,phys,old,dp,rfl,acc,level,by simpa using count,obs,cp.controls,
    scan,hh,ex,hx,same,billed,ep,hp,sim,clean,kind⟩
end NLARootDepthZero
end
