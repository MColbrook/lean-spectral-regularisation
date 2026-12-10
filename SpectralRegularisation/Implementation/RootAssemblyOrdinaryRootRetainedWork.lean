module

public import SpectralRegularisation.Implementation.RootAssemblyLiteralDepthZeroRescanWork
public import SpectralRegularisation.Implementation.RootAssemblyRootWithMiddleSolverWork
public import SpectralRegularisation.Implementation.RootAssemblyBranchFromOriginalInputWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootDepthZero
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootRecurrentSelector
  NLARootGeneralGenerator NLAExternalUniformMatrixBackend NLARootTerminalContinuation
  NLARootAssemblyPrivateArena NLARootAssemblyPrivateDescent NLAIndividualReferenceSelector
  NLARootInstalledPublication NLARootAssemblyFirstPublicLayout NLARootDepthTwo NLARootDepthOne
open scoped Matrix.Norms.L2Operator

def rootConstant:ℝ:=max ((2:ℝ)^100) threeStageConstant

theorem correct_coefficient {n:ℕ} {A:CMatrix n} {o:Output n} {δ k K:ℝ} (hd:0<δ) (bound:k≤K)
    (h:CorrectOutput A δ k o):CorrectOutput A δ K o:=by
  obtain ⟨a,b,c,d,e,f,g⟩:=h
  exact ⟨a,b,c,d,e,f,g.trans (mul_le_mul_of_nonneg_right bound (Real.rpow_nonneg (by positivity) _))⟩

/-- For every input above the acceleration threshold the flag-free root prefix
makes its actual retained/batch decision. When retained, one fixed root program
reads the physical count and returns all seven Challenge conclusions. Its only
middle assumption is the complete, actual ordinary program on the middle's
live low-weight batch exit. -/
theorem literal_root_retained_of_middle_batch :
    ∃ pilot:Program,∀ batch:Program,MiddleBatchCompletion pilot batch →
    ∃ (pre code:Program),∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),2^20≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (tp:ℕ) (raw r:MachineState), execute pre tp (initialState n A δ)=some raw ∧ Halted pre raw ∧ raw.indices 0=n ∧
      ((raw.indices 114016=0 ∧ raw.indices 114013≤paperM n 0) ∨
       (raw.indices 114016=2 ∧ paperM n 0<raw.indices 114013 ∧ totalWeight r<n)) ∧
      (raw.indices 114016=0 → ∃ tc f, execute code (publicChoiceTicks n tp tc) (initialState n A δ)=some f ∧
        Halted code f ∧ CorrectOutput A δ rootConstant (decodeOutput n f.memory)):=by
  obtain ⟨pilot,build⟩:=root_with_middle_batch_completion
  obtain ⟨q,R,sch,C,hq,_,_,_,adopt⟩:=uniform_retained_adoption
  obtain ⟨be⟩:=exists_uniform_backend_below_238
  obtain ⟨pre,K,hK,observe⟩:=literal_depth_zero_rescan sch hq be adopt
  obtain ⟨suffix,Y,hY,empty⟩:=publish_empty_trailing
  refine ⟨pilot,?_⟩
  intro batch finished
  obtain ⟨child,positive⟩:=build batch finished
  let plus:=correctedPublication (selectProgram pre) child
  let stop:=sequenceProgram (fixedProgram pre) suffix
  refine ⟨pre,choosePublic pre 114013 plus stop,?_⟩
  intro n A δ large normA pos half
  obtain ⟨p,dim,base,j,tt,it,vt,b,r,s,raw,phys,old,dep,pt,acc,obs,ctl,scan,hh,trace,halt,mem,idx,pe,ph,sim,clean,kind,cost⟩:=
    observe n A δ large normA pos half
  subst n
  subst δ
  have dw:raw.indices 0=p.n:=(congrFun idx 0).trans (obs.result.cache.stable.dimension.trans obs.scan_dimension)
  refine ⟨_,raw,r,trace,halt,dw,by simpa only [idx,←dep] using kind,?_⟩
  intro flag
  by_cases more:0<raw.indices 114013
  · obtain ⟨ticks,childTicks,m,out,run,done,_,_,_,_,_,ok⟩:=
      positive (selectProgram pre) dep obs ctl scan hh acc (by simpa only [←idx] using flag)
        (by simpa only [←idx] using more) pe ph sim clean
    have full:=correct_coefficient p.delta_positive (le_max_right ((2:ℝ)^100) threeStageConstant) ok
    have sel:(if 0<raw.indices 114013 then plus else stop)=plus:=if_pos more
    obtain ⟨last,ex,hl,eq⟩:=choose_public_run (flag:=114013) A p.delta pre plus stop raw out trace halt dw
      (by rw [sel];exact run) (by rw [sel];exact done)
    exact ⟨_,last,ex,hl,eq.symm ▸ full⟩
  · have zero:s.indices 114013=0:=by rw [←idx];omega
    have same:referenceOutput p.n A raw=referenceOutput p.n A s:=by
      simp only [referenceOutput,physicalB,physicalValues,physicalX,physicalW,mem,idx]
    obtain ⟨u,k,out,run,done,_,_,ok,_,_,_⟩:=empty pre obs acc zero trace halt same
    have full:=correct_coefficient p.delta_positive (le_max_left ((2:ℝ)^100) threeStageConstant) ok
    have sel:(if 0<raw.indices 114013 then plus else stop)=stop:=if_neg more
    obtain ⟨last,ex,hl,eq⟩:=choose_public_run (flag:=114013) A p.delta pre plus stop raw out trace halt dw
      (by rw [sel];exact run) (by rw [sel];exact done)
    exact ⟨_,last,ex,hl,eq.symm ▸ full⟩
end NLARootDepthZero
end
