module

public import SpectralRegularisation.Implementation.RootAssemblyOrdinaryCompactedRescanWork
public import SpectralRegularisation.Implementation.RootAssemblyMiddleBranchPriceWork
public import SpectralRegularisation.Implementation.RootAssemblyDepthOneRootChargedReturnWork
public import SpectralRegularisation.Implementation.RootAssemblyPricedMiddleCompletionWork
public import SpectralRegularisation.Implementation.RootAssemblyRootOrdinaryRetainedScanWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootDepthZero
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootLocalStagePotential NLARootIndividualReference
  NLARootRecurrentSelector NLARootGeneralGenerator NLAExternalUniformMatrixBackend NLAIndividualReferenceSelector
  NLARootDepthOne NLARootDepthTwo NLARootAssemblyPrivateDescent NLARootInstalledPublication
  NLARootAssemblyFirstPublicLayout NLARootCubicMainLogRate NLARootGlobalExponentBudget
open scoped Matrix.Norms.L2Operator
attribute [local irreducible] choosePublic correctedPublication

/-- For any fixed program solving positive middle inputs with its parent
clock, one actual depth-zero program reads the compacted stopping count,
publishes all seven decoded clauses and pays its own full retained return. -/
theorem root_compacted_retained_with_price {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C) (middle:Program) {U:ℝ} (hU:0<U)
    (solves:∀ (n:ℕ) (A:CMatrix n) (η:ℝ),0<n → ‖A‖≤1 → 0<η → η<1/2 →
      ∃ (u:ℕ) (f:MachineState),execute middle u (initialState n A η)=some f ∧ Halted middle f ∧
        ParentPrice U n η u ∧ ChildOutput A η (decodeOutput n f.memory) ∧ MiddleAnswer n A η (decodeOutput n f.memory)):
    ∃ (pre code:Program) (J V:ℝ),0<J ∧ 0<V ∧ ∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),2^20≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
      ∃ (t:ℕ) (raw r:MachineState),execute pre t (initialState n A δ)=some raw ∧ Halted pre raw ∧ raw.indices 0=n ∧
        (t:ℝ)≤J*ordinaryRate n δ ∧
        ((raw.indices 114016=0 ∧ raw.indices 114013≤paperM n 0) ∨
         (raw.indices 114016=2 ∧ paperM n 0<raw.indices 114013 ∧ totalWeight r<n)) ∧
        (raw.indices 114016=0 → ∃ (ticks:ℕ) (f:MachineState),execute code ticks (initialState n A δ)=some f ∧
         Halted code f ∧ CorrectOutput A δ rootConstant (decodeOutput n f.memory) ∧ (ticks:ℝ)≤V*ordinaryRate n δ):=by
  obtain ⟨pre,J,hJ,pilot⟩:=ordinary_compacted_rescan 0 (by decide) sch hq be adopt
  obtain ⟨suffix,Y,hY,empty⟩:=publish_empty_trailing
  let plus:=correctedPublication (selectProgram pre) middle
  let stop:=sequenceProgram (fixedProgram pre) suffix
  let V:=max (positiveMiddlePrice J U) (emptyMiddlePrice J Y)
  have hP:0<positiveMiddlePrice J U:=by
    unfold positiveMiddlePrice
    have:=main_log_coefficient_positive 1 12 (by norm_num)
    positivity
  refine ⟨pre,choosePublic pre 114013 plus stop,J,V,hJ,hP.trans_le (le_max_left _ _),?_⟩
  intro n A δ large normA pos half
  obtain ⟨p,dim,base,j,t,v,b,r,s,raw,phys,old,dep,dt,acc,level,steps,obs,ctl,scan,hh,trace,halt,same,price,pe,ph,sim,clean,kind⟩:=
    pilot n A δ large normA pos half
  subst n
  subst δ
  have idx:=congrArg MachineState.indices same
  have mem:=congrArg MachineState.memory same
  change raw.indices=s.indices at idx
  change raw.memory=s.memory at mem
  have nw:raw.indices 0=p.n:=(congrFun idx 0).trans (obs.result.cache.stable.dimension.trans obs.scan_dimension)
  have original:(t:ℝ)≤J*ordinaryRate p.n p.delta:=by simpa only [ordinaryRate,←mul_assoc] using price
  have rr:0≤ordinaryRate p.n p.delta:=by unfold ordinaryRate;positivity
  have top:p.delta≤1:=by linarith only [p.delta_half]
  refine ⟨t,raw,r,trace,halt,nw,original,by simpa only [idx,dep] using kind,?_⟩
  intro flag
  have sf:s.indices 114016=0:=by rwa [idx] at flag
  by_cases more:0<raw.indices 114013
  · obtain ⟨u,v,m,out,run,done,relative,paid,count,positiveD,lt,reduced,ok⟩:=
      root_with_middle_solver middle (ParentPrice U) solves (selectProgram pre) dep obs ctl scan hh acc sf
        (by simpa only [←idx] using more) pe ph sim clean
    have selected:(if 0<raw.indices 114013 then plus else stop)=plus:=if_pos more
    obtain ⟨last,c,h,eq⟩:=choose_public_run (flag:=114013) A p.delta pre plus stop raw out trace halt nw
      (by rw [selected];exact run) (by rw [selected];exact done)
    have childCost:=paid p.n p.delta p.order lt.le reduced rfl p.delta_positive top
    have ub:U≤U*13^12:=le_mul_of_one_le_right hU.le (by norm_num)
    have cu:=childCost.trans (mul_le_mul_of_nonneg_right ub rr)
    have rc:=(Nat.cast_le (α:=ℝ)).mpr relative
    push_cast at rc
    have bill:=positive_middle_price p.order (le_refl p.n) p.delta_positive top original (K:=U) (tc:=u) (by push_cast;linarith only [rc,cu])
    have full:=correct_coefficient p.delta_positive (le_max_right ((2:ℝ)^100) threeStageConstant) ok
    exact ⟨_,last,c,h,eq.symm ▸ full,bill.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) rr)⟩
  · have zero:s.indices 114013=0:=by rw [←idx];omega
    have agree:referenceOutput p.n A raw=referenceOutput p.n A s:=by
      simp only [referenceOutput,physicalB,physicalValues,physicalX,physicalW,mem,idx]
    obtain ⟨u,k,out,run,done,before,after,ok,_,mass,gap⟩:=empty pre obs acc zero trace halt agree
    have selected:(if 0<raw.indices 114013 then plus else stop)=stop:=if_neg more
    obtain ⟨last,c,h,eq⟩:=choose_public_run (flag:=114013) A p.delta pre plus stop raw out trace halt nw
      (by rw [selected];exact run) (by rw [selected];exact done)
    have bill:=empty_middle_price p.order (le_refl p.n) p.delta_positive top hY.le original before after
    have full:=correct_coefficient p.delta_positive (le_max_left ((2:ℝ)^100) threeStageConstant) ok
    exact ⟨_,last,c,h,eq.symm ▸ full,bill.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) rr)⟩
end NLARootDepthZero
end
