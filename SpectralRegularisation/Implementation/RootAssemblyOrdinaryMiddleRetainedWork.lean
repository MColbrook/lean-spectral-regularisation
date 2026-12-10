module

public import SpectralRegularisation.Implementation.RootAssemblyMiddleOutputContractsWork
public import SpectralRegularisation.Implementation.RootAssemblyLiteralDepthOneRescanWork
public import SpectralRegularisation.Implementation.RootAssemblyDepthOneTimedTerminalReturnWork
public import SpectralRegularisation.Implementation.RootAssemblyPublicEmptyTrailingWork
public import SpectralRegularisation.Implementation.RootAssemblyPositiveTerminalQuantitiesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1300000
namespace NLARootDepthOne
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootRecurrentSelector
  NLARootTerminalClock NLARootGeneralGenerator NLAExternalUniformMatrixBackend NLARootTerminalContinuation
  NLARootTerminalCompact NLARootAssemblyPrivateArena NLARootAssemblyPrivateDescent NLAIndividualReferenceSelector
  NLARootInstalledPublication NLARootAssemblyFirstPublicLayout NLARootDepthTwo NLARootAssemblyChildReceiver
open scoped Matrix.Norms.L2Operator

theorem ordinary_depth_one_retained_returns :
    ∃ (pre zeroCode positiveCode:Program),∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),
    2^20≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (p:Parameters) (dim:p.n=n) (t:ℕ) (raw r:MachineState),
      p.depth=1 ∧ p.delta=δ ∧ execute pre t (initialState n A δ)=some raw ∧ Halted pre raw ∧ raw.indices 0=n ∧
      ((raw.indices 114016=0 ∧ raw.indices 114013≤paperM n 1) ∨
       (raw.indices 114016=2 ∧ paperM n 1<raw.indices 114013 ∧ totalWeight r<n)) ∧
      (raw.indices 114016=0 → raw.indices 114013=0 → ∃ k f,
        execute zeroCode k (initialState n A δ)=some f ∧ Halted zeroCode f ∧
        CorrectOutput A δ ((2:ℝ)^100) (decodeOutput n f.memory) ∧
        projectorMass (decodeOutput n f.memory)≤8*Q p*Real.sqrt n ∧ inverseGap A (decodeOutput n f.memory)≤Q p) ∧
      (raw.indices 114016=0 → 0<raw.indices 114013 → ∃ u f,
        execute positiveCode u (initialState n A δ)=some f ∧ Halted positiveCode f ∧
        ChildOutput A δ (decodeOutput n f.memory) ∧ MiddlePositive n A δ (decodeOutput n f.memory)):=by
  obtain ⟨q,R,sch,C,hq,_,_,_,adopt⟩:=uniform_retained_adoption
  obtain ⟨be⟩:=exists_uniform_backend_below_238
  obtain ⟨pre,K,hK,observe⟩:=literal_depth_one_rescan sch hq be adopt
  obtain ⟨child,J,D,hJ,hD,positive⟩:=depth_one_parent_timed_estimate sch hq be adopt
  obtain ⟨suffix,Y,hY,empty⟩:=publish_empty_trailing
  refine ⟨pre,sequenceProgram (fixedProgram pre) suffix,correctedPublication (selectProgram pre) child,?_⟩
  intro n A δ large normA pos half
  obtain ⟨p,dim,base,j,tt,it,vt,b,r,s,raw,phys,old,dep,pt,acc,obs,ctl,scan,hh,trace,stop,mem,idx,privateTrace,halt,sim,clean,kind,cost⟩:=
    observe n A δ large normA pos half
  subst n
  subst δ
  have nword:raw.indices 0=p.n:=(congrFun idx 0).trans (obs.result.cache.stable.dimension.trans obs.scan_dimension)
  refine ⟨p,rfl,_,raw,r,dep,rfl,trace,stop,nword,?_,?_,?_⟩
  · simpa only [idx,←dep] using kind
  · intro _ zero
    have same:referenceOutput p.n A raw=referenceOutput p.n A s:=by
      simp only [referenceOutput,physicalB,physicalValues,physicalX,physicalW,mem,idx]
    obtain ⟨u,k,f,run,stop,_,_,ok,_,mass,gap⟩:=empty pre obs acc (by simpa only [←idx] using zero) trace stop same
    exact ⟨_,f,run,stop,ok,mass,gap⟩
  · intro flag bad
    obtain ⟨u,v,m,out,par,f,hm,e,z,run,done,_,_,_,positiveD,_,_,sys,post,_,_,_,stage⟩:=
      positive (selectProgram pre) dep obs ctl scan hh acc (by simpa only [←idx] using flag)
        (by simpa only [←idx] using bad) privateTrace halt sim clean
    obtain ⟨L,quant⟩:=quantities_of_positive_terminal positiveD (by have h:=p.delta_positive;positivity)
      (by have h:=p.delta_half;have p0:=p.delta_positive;linarith) sys post
    exact ⟨u,out,run,done,stage.output,p,rfl,_,L,_,_,dep,rfl,positiveD,stage,quant⟩
end NLARootDepthOne
end
