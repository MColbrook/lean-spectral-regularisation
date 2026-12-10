module

public import SpectralRegularisation.Implementation.RootAssemblyOrdinaryRootRetainedWork
public import SpectralRegularisation.Implementation.RootAssemblyProtectedPilotWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootDepthZero
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootRecurrentSelector
  NLARootTerminalContinuation NLARootAssemblyPrivateDescent NLAIndividualReferenceSelector
  NLARootInstalledPublication NLARootAssemblyFirstPublicLayout NLARootDepthTwo NLARootDepthOne
open scoped Matrix.Norms.L2Operator

/-- A normal ordinary execution ending in the retained scan. Embedding the
rescan in a surrounding program may change only its terminal program counter. -/
def ReachesRootRetainedScan (pre:Program) (n:ℕ) (A:CMatrix n) (δ:ℝ):Prop :=
  ∃ (p:Parameters) (dim:p.n=n) (base:CMatrix p.n) (j t scanTime:ℕ) (b r s raw:MachineState),
    p.depth=0 ∧ p.delta=δ ∧ accelerated p ∧
    RoundObservation p (cast (congrArg CMatrix dim.symm) A) base j b r s ∧ RoundControls p b ∧
    execute secondSelector scanTime {b with pc:=0}=some s ∧ Halted secondSelector s ∧ s.indices 114016=0 ∧
    execute pre t (initialState n A δ)=some raw ∧ Halted pre raw ∧
    ({raw with pc:=0}:MachineState)={s with pc:=0}


/-- Publish a retained root rescan reached after any sequence of earlier
updates. The same checked middle program serves every positive child. The
count is physically tested, including the zero-count publication. -/
theorem root_publication_for_retained_scan :
    ∃ pilot:Program,∀ batch:Program,MiddleBatchCompletion pilot batch →
    ∀ pre:Program, ∃ code:Program,∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),ReachesRootRetainedScan pre n A δ →
    ∃ ticks f,execute code ticks (initialState n A δ)=some f ∧ Halted code f ∧
      CorrectOutput A δ rootConstant (decodeOutput n f.memory):=by
  obtain ⟨pilot,build⟩:=root_with_middle_batch_completion
  obtain ⟨suffix,Y,hY,empty⟩:=publish_empty_trailing
  refine ⟨pilot,?_⟩
  intro batch finished pre
  obtain ⟨child,positive⟩:=build batch finished
  let plus:=correctedPublication (selectProgram pre) child
  let stop:=sequenceProgram (fixedProgram pre) suffix
  refine ⟨choosePublic pre 114013 plus stop,?_⟩
  intro n A δ reached
  obtain ⟨p,dim,base,j,t,scanTime,b,r,s,raw,dep,dt,acc,obs,ctl,scan,hh,flag,ep,hp,same⟩:=reached
  subst n
  subst δ
  have mem:=congrArg MachineState.memory same
  have idx:=congrArg MachineState.indices same
  change raw.memory=s.memory at mem
  change raw.indices=s.indices at idx
  have dw:raw.indices 0=p.n:=(congrFun idx 0).trans (obs.result.cache.stable.dimension.trans obs.scan_dimension)
  obtain ⟨phys,privateRun,privateHalt,sim,free⟩:=protected_pilot A p.delta pre raw ep hp
  rw [same] at sim
  by_cases more:0<raw.indices 114013
  · obtain ⟨ticks,childTicks,m,out,run,done,_,_,_,_,_,ok⟩:=positive (selectProgram pre) dep obs ctl scan hh acc flag
        (by simpa only [←idx] using more) privateRun privateHalt sim (free 1 (by decide))
    have full:=correct_coefficient p.delta_positive (le_max_right ((2:ℝ)^100) threeStageConstant) ok
    have sel:(if 0<raw.indices 114013 then plus else stop)=plus:=if_pos more
    obtain ⟨last,ex,hl,eq⟩:=choose_public_run (flag:=114013) A p.delta pre plus stop raw out ep hp dw
      (by rw [sel];exact run) (by rw [sel];exact done)
    exact ⟨_,last,ex,hl,eq.symm ▸ full⟩
  · have zero:s.indices 114013=0:=by rw [←idx];omega
    have agree:referenceOutput p.n A raw=referenceOutput p.n A s:=by
      simp only [referenceOutput,physicalB,physicalValues,physicalX,physicalW,mem,idx]
    obtain ⟨u,k,out,run,done,_,_,ok,_,_,_⟩:=empty pre obs acc zero ep hp agree
    have full:=correct_coefficient p.delta_positive (le_max_left ((2:ℝ)^100) threeStageConstant) ok
    have sel:(if 0<raw.indices 114013 then plus else stop)=stop:=if_neg more
    obtain ⟨last,ex,hl,eq⟩:=choose_public_run (flag:=114013) A p.delta pre plus stop raw out ep hp dw
      (by rw [sel];exact run) (by rw [sel];exact done)
    exact ⟨_,last,ex,hl,eq.symm ▸ full⟩
end NLARootDepthZero
end
