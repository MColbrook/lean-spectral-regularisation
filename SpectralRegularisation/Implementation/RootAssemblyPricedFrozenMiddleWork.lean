module

public import SpectralRegularisation.Implementation.RootAssemblyFrozenOrdinaryPositiveWork
public import SpectralRegularisation.Implementation.RootAssemblyFrozenZeroPublicationWork
public import SpectralRegularisation.Implementation.RootAssemblyFullClockFromBatchesWork
public import SpectralRegularisation.Implementation.RootAssemblyOrdinaryCompactedRescanWork
public import SpectralRegularisation.Implementation.RootAssemblyMiddleBranchPriceWork
public import SpectralRegularisation.Implementation.RootAssemblyDepthOneRootChargedReturnWork
public import SpectralRegularisation.Implementation.RootAssemblyMiddleCheckpointPublicationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootDepthOne
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootLocalStagePotential NLARootIndividualReference
  NLARootRecurrentSelector NLARootGeneralGenerator NLAExternalUniformMatrixBackend NLAIndividualReferenceSelector
  NLARootDepthZero NLARootDepthTwo NLARootAssemblyPrivateDescent NLARootInstalledPublication
  NLARootAssemblyFirstPublicLayout NLARootCubicMainLogRate NLARootGlobalExponentBudget
open scoped Matrix.Norms.L2Operator
attribute [local irreducible] choosePublic correctedPublication

/-- A depth-one frozen stop chooses its publication by the physically retained
count. For each real returned state, every compatible root pays for the same
child call and the same elapsed publication time. -/
theorem publish_priced_frozen_middle (pre:Program) {J:ℝ} (hJ:0<J) {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R)
    (hq:2≤q) (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C):
    ∃ (code:Program) (V:ℝ),0<V ∧ ∀ {p:Parameters} {A:CMatrix p.n} {t:ℕ} {s:MachineState} {scores:Fin p.n→ℝ} {flags:Finset (Fin p.n)},
      p.depth=1 → FrozenStop pre p A t s scores flags → ParentPrice J p.n p.delta t →
      ∃ (ticks:ℕ) (out:MachineState),execute code ticks (initialState p.n A p.delta)=some out ∧ Halted code out ∧
        ChildOutput A p.delta (decodeOutput p.n out.memory) ∧ LargeAnswer p.n A p.delta (decodeOutput p.n out.memory) ∧
        ParentPrice V p.n p.delta ticks:=by
  obtain ⟨child,K,hK,solves⟩:=positive_quartic_solver sch hq be adopt
  obtain ⟨suffix,Y,hY,empty⟩:=publish_frozen_zero
  let plus:=correctedPublication (selectProgram pre) child
  let stop:=sequenceProgram (fixedProgram pre) suffix
  let V:=max (positiveMiddlePrice J K) (emptyMiddlePrice J Y)
  have hP:0<positiveMiddlePrice J K:=by
    unfold positiveMiddlePrice
    have:=main_log_coefficient_positive 1 12 (by norm_num)
    positivity
  refine ⟨choosePublic pre 114013 plus stop,V,hP.trans_le (le_max_left _ _),?_⟩
  intro p A t s scores flags dep F priced
  by_cases more:0<s.indices 114013
  · have has:0<flags.card:=by rwa [F.installed.count] at more
    obtain ⟨u,v,m,out,par,f,hm,e,z,run,done,relative,paid,count,positiveD,lt,_,cut,sys,post,_,stage⟩:=
      publish_frozen_ordinary_positive child (QuarticPaid K) Post solves pre F has
    obtain ⟨L,quant⟩:=quantities_of_positive_terminal positiveD (by have:=p.delta_positive;positivity)
      (by have:=p.delta_half;have:=p.delta_positive;linarith) sys post
    have cert:MiddlePositive p.n A p.delta (decodeOutput p.n out.memory):=⟨p,rfl,_,L,_,_,dep,rfl,positiveD,stage,quant⟩
    have selected:(if 0<s.indices 114013 then plus else stop)=plus:=if_pos more
    obtain ⟨last,c,h,eq⟩:=choose_public_run (flag:=114013) A p.delta pre plus stop s out F.run F.halt F.installed.dimension
      (by rw [selected];exact run) (by rw [selected];exact done)
    refine ⟨_,last,c,h,eq.symm ▸ stage.output,Or.inr (eq.symm ▸ cert),?_⟩
    intro N δ hn dom first tol pos small
    have rate:0≤ordinaryRate N δ:=by unfold ordinaryRate;positivity
    have low:=NLARootTerminalClock.recursive_quartic_charge hn positiveD (lt.le.trans dom) first (cut dep) pos small hK.le
    have adjust:p.delta/64=δ/4096:=by rw [tol];ring
    unfold QuarticPaid at paid
    rw [adjust] at paid
    have charge:(v:ℝ)≤20+(K*13^12)*ordinaryRate N δ:=by
      unfold ordinaryRate
      rw [←mul_assoc]
      linarith only [paid,low]
    have rc:=(Nat.cast_le (α:=ℝ)).mpr relative
    push_cast at rc
    have bill:=positive_middle_price hn dom pos small (priced N δ hn dom first tol pos small) (K:=K) (tc:=u)
      (by push_cast;linarith only [rc,charge])
    exact bill.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) rate)
  · have zero:flags.card=0:=by rw [F.installed.count] at more;omega
    obtain ⟨u,k,out,run,done,before,after,ok,_,mass,gap⟩:=empty pre F.installed F.normalized F.accelerated zero F.run F.halt
    have cert:MiddleEmpty p.n A p.delta (decodeOutput p.n out.memory):=⟨p,rfl,dep,rfl,F.accelerated,ok,mass,gap⟩
    have selected:(if 0<s.indices 114013 then plus else stop)=stop:=if_neg more
    obtain ⟨last,c,h,eq⟩:=choose_public_run (flag:=114013) A p.delta pre plus stop s out F.run F.halt F.installed.dimension
      (by rw [selected];exact run) (by rw [selected];exact done)
    refine ⟨_,last,c,h,eq.symm ▸ child_output_of_correct ok,Or.inl (eq.symm ▸ cert),?_⟩
    intro N δ hn dom first tol pos small
    have rate:0≤ordinaryRate N δ:=by unfold ordinaryRate;positivity
    have bill:=empty_middle_price hn dom pos small hY.le (priced N δ hn dom first tol pos small) before after
    exact bill.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) rate)
end NLARootDepthOne
end
