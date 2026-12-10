module

public import SpectralRegularisation.Implementation.RootAssemblyCompactedPaidRootReturnWork
public import SpectralRegularisation.Implementation.RootAssemblyCompactedMiddlePriceContractWork
public import SpectralRegularisation.Implementation.RootAssemblyMixedFinalScanWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
namespace NLARootBatch.MixedReference
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootLocalStagePotential
  NLARootIndividualReference NLARootRecurrentSelector NLARootGeneralGenerator NLAExternalUniformMatrixBackend
  NLAIndividualReferenceSelector NLARootDepthZero NLARootDepthOne NLARootDepthTwo
  NLARootAssemblyPrivateDescent NLARootInstalledPublication NLARootAssemblyFirstPublicLayout
  NLARootCubicMainLogRate NLARootGlobalExponentBudget
open scoped Matrix.Norms.L2Operator
attribute [local irreducible] choosePublic correctedPublication

/-- Reuse the checked positive and empty retained publications after any
actual mixed prefix. The protected pilot is identified with the observed
scan by equality of the complete reset states. -/
theorem publish_priced_retained_root (pre middle : Program) {J U : ℝ} (hJ : 0<J) (hU : 0<U)
    (solves : ∀ (d : ℕ) (B : CMatrix d) (η : ℝ),0<d → ‖B‖≤1 → 0<η → η<1/2 →
      ∃ (u : ℕ) (f : MachineState),execute middle u (initialState d B η)=some f ∧ Halted middle f ∧
        ParentPrice U d η u ∧ ChildOutput B η (decodeOutput d f.memory) ∧ MiddleAnswer d B η (decodeOutput d f.memory)) :
    ∃ (code : Program) (V : ℝ),0<V ∧ ∀ {p : Parameters} {A base : CMatrix p.n} {t : ℕ} {raw : MachineState},
      p.depth=0 → accelerated p → ObservedRetained p A base raw →
      execute pre t (initialState p.n A p.delta)=some raw → Halted pre raw →
      (t : ℝ)≤J*ordinaryRate p.n p.delta →
      ∃ (ticks : ℕ) (out : MachineState),execute code ticks (initialState p.n A p.delta)=some out ∧ Halted code out ∧
        CorrectOutput A p.delta rootConstant (decodeOutput p.n out.memory) ∧ (ticks : ℝ)≤V*ordinaryRate p.n p.delta := by
  obtain ⟨suffix,Y,hY,empty⟩:=publish_empty_trailing
  let plus:=correctedPublication (selectProgram pre) middle
  let stop:=sequenceProgram (fixedProgram pre) suffix
  let V:=max (positiveMiddlePrice J U) (emptyMiddlePrice J Y)
  have hP:0<positiveMiddlePrice J U:=by
    unfold positiveMiddlePrice
    have:=main_log_coefficient_positive 1 12 (by norm_num)
    positivity
  refine ⟨choosePublic pre 114013 plus stop,V,hP.trans_le (le_max_left _ _),?_⟩
  intro p A base t raw dep acc reached trace halt original
  obtain ⟨j,scanTime,b,r,s,obs,ctl,scan,hh,flag,same⟩:=reached
  have mem:=congrArg MachineState.memory same
  have idx:=congrArg MachineState.indices same
  change raw.memory=s.memory at mem
  change raw.indices=s.indices at idx
  have dw:raw.indices 0=p.n:=(congrFun idx 0).trans (obs.result.cache.stable.dimension.trans obs.scan_dimension)
  obtain ⟨phys,pe,ph,sim,free⟩:=protected_pilot A p.delta pre raw trace halt
  rw [same] at sim
  have rr:0≤ordinaryRate p.n p.delta:=by unfold ordinaryRate;positivity
  have top:p.delta≤1:=by have:=p.delta_half;linarith
  by_cases more:0<raw.indices 114013
  · obtain ⟨u,v,m,out,run,done,relative,paid,count,positiveD,lt,reduced,ok⟩:=
      root_with_middle_solver middle (ParentPrice U) solves (selectProgram pre) dep obs ctl scan hh acc flag
        (by simpa only [←idx] using more) pe ph sim (free 1 (by decide))
    have selected:(if 0<raw.indices 114013 then plus else stop)=plus:=if_pos more
    obtain ⟨last,c,h,eq⟩:=choose_public_run (flag:=114013) A p.delta pre plus stop raw out trace halt dw
      (by rw [selected];exact run) (by rw [selected];exact done)
    have childCost:=paid p.n p.delta p.order lt.le reduced rfl p.delta_positive top
    have ub:U≤U*13^12:=le_mul_of_one_le_right hU.le (by norm_num)
    have cu:=childCost.trans (mul_le_mul_of_nonneg_right ub rr)
    have rc:=(Nat.cast_le (α:=ℝ)).mpr relative
    push_cast at rc
    have bill:=positive_middle_price p.order (le_refl p.n) p.delta_positive top original (K:=U) (tc:=u)
      (by push_cast;linarith only [rc,cu])
    have full:=correct_coefficient p.delta_positive (le_max_right ((2:ℝ)^100) threeStageConstant) ok
    exact ⟨_,last,c,h,eq.symm ▸ full,bill.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) rr)⟩
  · have zero:s.indices 114013=0:=by rw [←idx];omega
    have agree:referenceOutput p.n A raw=referenceOutput p.n A s:=by
      simp only [referenceOutput,physicalB,physicalValues,physicalX,physicalW,mem,idx]
    obtain ⟨u,k,out,run,done,before,after,ok,_,_,_⟩:=empty pre obs acc zero trace halt agree
    have selected:(if 0<raw.indices 114013 then plus else stop)=stop:=if_neg more
    obtain ⟨last,c,h,eq⟩:=choose_public_run (flag:=114013) A p.delta pre plus stop raw out trace halt dw
      (by rw [selected];exact run) (by rw [selected];exact done)
    have bill:=empty_middle_price p.order (le_refl p.n) p.delta_positive top hY.le original before after
    have full:=correct_coefficient p.delta_positive (le_max_left ((2:ℝ)^100) threeStageConstant) ok
    exact ⟨_,last,c,h,eq.symm ▸ full,bill.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) rr)⟩

/-- The retained depth-one publication is paid at every compatible parent,
including the actual recursive quartic child's time and both physical branches. -/
theorem publish_priced_retained_middle (pre : Program) {J : ℝ} (hJ : 0<J) {q R : ℕ}
    (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) (be : UniformBackend) {C : ℝ}
    (adopt : FastRetainedAdoption sch C) :
    ∃ (code : Program) (V : ℝ),0<V ∧ ∀ {p : Parameters} {A base : CMatrix p.n} {t : ℕ} {raw : MachineState},
      p.depth=1 → accelerated p → ObservedRetained p A base raw →
      execute pre t (initialState p.n A p.delta)=some raw → Halted pre raw → ParentPrice J p.n p.delta t →
      ∃ (ticks : ℕ) (out : MachineState),execute code ticks (initialState p.n A p.delta)=some out ∧ Halted code out ∧
        ChildOutput A p.delta (decodeOutput p.n out.memory) ∧ LargeAnswer p.n A p.delta (decodeOutput p.n out.memory) ∧
        ParentPrice V p.n p.delta ticks := by
  obtain ⟨child,K,hK,positive⟩:=depth_one_quartic_parent_return sch hq be adopt
  obtain ⟨suffix,Y,hY,empty⟩:=publish_empty_trailing
  let plus:=correctedPublication (selectProgram pre) child
  let stop:=sequenceProgram (fixedProgram pre) suffix
  let V:=max (positiveMiddlePrice J K) (emptyMiddlePrice J Y)
  have hP:0<positiveMiddlePrice J K:=by
    unfold positiveMiddlePrice
    have:=main_log_coefficient_positive 1 12 (by norm_num)
    positivity
  refine ⟨choosePublic pre 114013 plus stop,V,hP.trans_le (le_max_left _ _),?_⟩
  intro p A base t raw dep acc reached trace halt priced
  obtain ⟨j,scanTime,b,r,s,obs,ctl,scan,hh,flag,same⟩:=reached
  have mem:=congrArg MachineState.memory same
  have idx:=congrArg MachineState.indices same
  change raw.memory=s.memory at mem
  change raw.indices=s.indices at idx
  have dw:raw.indices 0=p.n:=(congrFun idx 0).trans (obs.result.cache.stable.dimension.trans obs.scan_dimension)
  obtain ⟨phys,pe,ph,sim,free⟩:=protected_pilot A p.delta pre raw trace halt
  rw [same] at sim
  by_cases more:0<raw.indices 114013
  · obtain ⟨u,v,m,out,par,f,hm,e,z,run,done,relative,paid,_,positiveD,lt,second,sys,post,_,_,_,stage⟩:=
      positive (selectProgram pre) dep obs ctl scan hh acc flag (by simpa only [←idx] using more) pe ph sim (free 1 (by decide))
    obtain ⟨L,quant⟩:=quantities_of_positive_terminal positiveD (by have:=p.delta_positive;positivity)
      (by have:=p.delta_half;have:=p.delta_positive;linarith) sys post
    have cert:MiddlePositive p.n A p.delta (decodeOutput p.n out.memory):=⟨p,rfl,_,L,_,_,dep,rfl,positiveD,stage,quant⟩
    have selected:(if 0<raw.indices 114013 then plus else stop)=plus:=if_pos more
    obtain ⟨last,c,h,eq⟩:=choose_public_run (flag:=114013) A p.delta pre plus stop raw out trace halt dw
      (by rw [selected];exact run) (by rw [selected];exact done)
    refine ⟨_,last,c,h,eq.symm ▸ stage.output,Or.inr (eq.symm ▸ cert),?_⟩
    intro N δ hn dom first tol pos small
    have rate:0≤ordinaryRate N δ:=by unfold ordinaryRate;positivity
    have low:=NLARootTerminalClock.recursive_quartic_charge hn positiveD (lt.le.trans dom) first second pos small hK.le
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
  · have zero:s.indices 114013=0:=by rw [←idx];omega
    have agree:referenceOutput p.n A raw=referenceOutput p.n A s:=by
      simp only [referenceOutput,physicalB,physicalValues,physicalX,physicalW,mem,idx]
    obtain ⟨u,k,out,run,done,before,after,ok,_,mass,gap⟩:=empty pre obs acc zero trace halt agree
    have cert:MiddleEmpty p.n A p.delta (decodeOutput p.n out.memory):=⟨p,rfl,dep,rfl,acc,ok,mass,gap⟩
    have selected:(if 0<raw.indices 114013 then plus else stop)=stop:=if_neg more
    obtain ⟨last,c,h,eq⟩:=choose_public_run (flag:=114013) A p.delta pre plus stop raw out trace halt dw
      (by rw [selected];exact run) (by rw [selected];exact done)
    refine ⟨_,last,c,h,eq.symm ▸ child_output_of_correct ok,Or.inl (eq.symm ▸ cert),?_⟩
    intro N δ hn dom first tol pos small
    have rate:0≤ordinaryRate N δ:=by unfold ordinaryRate;positivity
    have bill:=empty_middle_price hn dom pos small hY.le (priced N δ hn dom first tol pos small) before after
    exact bill.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) rate)
#print axioms publish_priced_retained_root
#print axioms publish_priced_retained_middle
end NLARootBatch.MixedReference
end
