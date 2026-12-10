module

public import SpectralRegularisation.Implementation.RootAssemblyDepthOneQuarticParentWork
public import SpectralRegularisation.Implementation.RootAssemblyOrdinaryMiddleRetainedWork
public import SpectralRegularisation.Implementation.RootAssemblyBranchFromOriginalInputWork
public import SpectralRegularisation.Implementation.RootAssemblyOrdinaryMiddleCompletionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 19000
namespace NLARootDepthOne
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootRecurrentSelector
  NLARootTerminalClock NLARootGeneralGenerator NLAExternalUniformMatrixBackend NLARootTerminalContinuation
  NLARootTerminalCompact NLARootAssemblyPrivateArena NLARootAssemblyPrivateDescent NLAIndividualReferenceSelector
  NLARootInstalledPublication NLARootAssemblyFirstPublicLayout NLARootDepthTwo NLARootAssemblyChildReceiver
open scoped Matrix.Norms.L2Operator

/-- A retained depth-one checkpoint, which may have been reached after batch
updates. It is witnessed by the halted ordinary and protected prefix runs
on the same input, and by the live retained flag in the rescan. -/
def RetainedCheckpoint (pre:Program) (n:ℕ) (A:CMatrix n) (δ:ℝ):Prop :=
  ∃ (p:Parameters) (dim:p.n=n) (base:CMatrix p.n) (j t scanTime:ℕ) (b r s raw phys:MachineState) (old:ℕ→ℝ),
    p.depth=1 ∧ p.delta=δ ∧ accelerated p ∧
    RoundObservation p (cast (congrArg CMatrix dim.symm) A) base j b r s ∧ RoundControls p b ∧
    execute secondSelector scanTime {b with pc:=0}=some s ∧ Halted secondSelector s ∧ s.indices 114016=0 ∧
    execute pre t (initialState n A δ)=some raw ∧ Halted pre raw ∧ raw.memory=s.memory ∧ raw.indices=s.indices ∧
    execute (selectProgram pre) (6*NLALiteralInputCopy.length n+17+3*t) (initialState n A δ)=some phys ∧
    Halted (selectProgram pre) phys ∧ Sim 0 (NLALiteralInputCopy.length n) old {s with pc:=0} {phys with pc:=0} ∧
    Clean 1 (NLALiteralInputCopy.length n) phys

theorem publish_retained_checkpoint (pre:Program):∃ code:Program,∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),
    RetainedCheckpoint pre n A δ → ∃ ticks f,execute code ticks (initialState n A δ)=some f ∧ Halted code f ∧
    ChildOutput A δ (decodeOutput n f.memory) ∧ LargeAnswer n A δ (decodeOutput n f.memory):=by
  obtain ⟨q,R,sch,C,hq,_,_,_,adopt⟩:=uniform_retained_adoption
  obtain ⟨be⟩:=exists_uniform_backend_below_238
  obtain ⟨child,K,hK,positive⟩:=depth_one_quartic_parent_return sch hq be adopt
  obtain ⟨suffix,Y,hY,empty⟩:=publish_empty_trailing
  let plus:=correctedPublication (selectProgram pre) child
  let stop:=sequenceProgram (fixedProgram pre) suffix
  refine ⟨choosePublic pre 114013 plus stop,?_⟩
  intro n A δ reached
  obtain ⟨p,dim,base,j,t,scanTime,b,r,s,raw,phys,old,dep,pt,acc,obs,ctl,scan,hh,flag,trace,halt,mem,idx,pe,ph,sim,clean⟩:=reached
  subst n
  subst δ
  have dimword:raw.indices 0=p.n:=(congrFun idx 0).trans (obs.result.cache.stable.dimension.trans obs.scan_dimension)
  by_cases more:0<raw.indices 114013
  · obtain ⟨u,v,m,out,par,f,hm,e,z,run,done,_,_,_,positiveD,_,_,sys,post,_,_,_,stage⟩:=
      positive (selectProgram pre) dep obs ctl scan hh acc flag (by simpa only [←idx] using more) pe ph sim clean
    obtain ⟨L,quant⟩:=quantities_of_positive_terminal positiveD (by have h:=p.delta_positive;positivity)
      (by have h:=p.delta_half;have ph:=p.delta_positive;linarith) sys post
    have cert:MiddlePositive p.n A p.delta (decodeOutput p.n out.memory):=⟨p,rfl,_,L,_,_,dep,rfl,positiveD,stage,quant⟩
    have selected:(if 0<raw.indices 114013 then plus else stop)=plus:=if_pos more
    obtain ⟨last,c,h,same⟩:=choose_public_run (flag:=114013) A p.delta pre plus stop raw out trace halt dimword
      (by rw [selected];exact run) (by rw [selected];exact done)
    exact ⟨_,last,c,h,same.symm ▸ stage.output,Or.inr (same.symm ▸ cert)⟩
  · have zero:s.indices 114013=0:=by rw [←idx];omega
    have same:referenceOutput p.n A raw=referenceOutput p.n A s:=by
      simp only [referenceOutput,physicalB,physicalValues,physicalX,physicalW,mem,idx]
    obtain ⟨u,k,out,run,done,_,_,ok,_,mass,gap⟩:=empty pre obs acc zero trace halt same
    have cert:MiddleEmpty p.n A p.delta (decodeOutput p.n out.memory):=⟨p,rfl,dep,rfl,acc,ok,mass,gap⟩
    have selected:(if 0<raw.indices 114013 then plus else stop)=stop:=if_neg more
    obtain ⟨last,c,h,equal⟩:=choose_public_run (flag:=114013) A p.delta pre plus stop raw out trace halt dimword
      (by rw [selected];exact run) (by rw [selected];exact done)
    exact ⟨_,last,c,h,equal.symm ▸ child_output_of_correct ok,Or.inl (equal.symm ▸ cert)⟩

/-- To discharge the live batch obligation it suffices to run a physical
prefix to a retained scan. The checked publication handles both output cases. -/
theorem middle_batch_of_retained_checkpoints (pilot pre:Program)
    (finish:∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),2^20≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
      ∀ (tp:ℕ) (raw:MachineState),execute pilot tp (initialState n A δ)=some raw → Halted pilot raw →
      raw.indices 114016=2 → RetainedCheckpoint pre n A δ): ∃ batch:Program,MiddleBatchCompletion pilot batch:=by
  obtain ⟨batch,publish⟩:=publish_retained_checkpoint pre
  exact ⟨batch,fun n A δ large normA pos half tp raw ep hp flag=>publish n A δ (finish n A δ large normA pos half tp raw ep hp flag)⟩
end NLARootDepthOne
end
