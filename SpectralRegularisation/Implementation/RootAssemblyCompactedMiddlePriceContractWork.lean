module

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
  NLARootAssemblyFirstPublicLayout NLARootCubicMainLogRate NLARootGlobalExponentBudget NLARootTerminalClock
open scoped Matrix.Norms.L2Operator
attribute [local irreducible] choosePublic correctedPublication

/-- The child's clock can be charged to every compatible original input. -/
def ParentPrice (V:ℝ) (n:ℕ) (η:ℝ) (ticks:ℕ):Prop := ∀ (N:ℕ) (δ:ℝ),2≤N → n≤N → n^1000≤N^947 →
  η=δ/64 → 0<δ → δ≤1 → (ticks:ℝ)≤V*ordinaryRate N δ

/-- A single depth-one Challenge program handles either retained exit following
the actual compacted individual stretch. The executed publication and its pilot
are charged to the original parent's cubic-logarithmic bound. The parent size
and tolerance certify the charge and are not inputs to this child program. -/
theorem compacted_middle_return_with_price {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C):
    ∃ (pre code:Program) (J V:ℝ),0<J ∧ 0<V ∧ ∀ (n:ℕ) (A:CMatrix n) (η:ℝ),
      2^20≤n → ‖A‖≤1 → 0<η → η<1/2 →
      ∃ (t:ℕ) (raw r:MachineState),execute pre t (initialState n A η)=some raw ∧ Halted pre raw ∧ raw.indices 0=n ∧
      (t:ℝ)≤J*ordinaryRate n η ∧
      ((raw.indices 114016=0 ∧ raw.indices 114013≤paperM n 1) ∨
       (raw.indices 114016=2 ∧ paperM n 1<raw.indices 114013 ∧ totalWeight r<n)) ∧
      (raw.indices 114016=0 → ∃ (ticks:ℕ) (f:MachineState),execute code ticks (initialState n A η)=some f ∧
         Halted code f ∧ ChildOutput A η (decodeOutput n f.memory) ∧ LargeAnswer n A η (decodeOutput n f.memory) ∧
         ParentPrice V n η ticks):=by
  obtain ⟨pre,J,hJ,pilot⟩:=ordinary_compacted_rescan 1 (by decide) sch hq be adopt
  obtain ⟨child,K,hK,positive⟩:=depth_one_quartic_parent_return sch hq be adopt
  obtain ⟨suffix,Y,hY,empty⟩:=publish_empty_trailing
  let plus:=correctedPublication (selectProgram pre) child
  let stop:=sequenceProgram (fixedProgram pre) suffix
  let B:=J*7^12
  let V:=max (positiveMiddlePrice B K) (emptyMiddlePrice B Y)
  have hB:0<B:=by dsimp [B];positivity
  have hP:0<positiveMiddlePrice B K:=by
    unfold positiveMiddlePrice
    have:=main_log_coefficient_positive 1 12 (by norm_num)
    positivity
  refine ⟨pre,choosePublic pre 114013 plus stop,J,V,hJ,hP.trans_le (le_max_left _ _),?_⟩
  intro n A η large normA pos half
  obtain ⟨p,dim,base,j,t,v,b,r,s,raw,phys,old,dep,dt,acc,level,steps,obs,ctl,scan,hh,trace,halt,same,price,pe,ph,sim,clean,kind⟩:=
    pilot n A η large normA pos half
  subst n
  subst η
  have idx:=congrArg MachineState.indices same
  have mem:=congrArg MachineState.memory same
  change raw.indices=s.indices at idx
  change raw.memory=s.memory at mem
  have dimword:raw.indices 0=p.n:=(congrFun idx 0).trans (obs.result.cache.stable.dimension.trans obs.scan_dimension)
  have original:(t:ℝ)≤J*ordinaryRate p.n p.delta:=by simpa only [ordinaryRate,←mul_assoc] using price
  refine ⟨t,raw,r,trace,halt,dimword,original,by simpa only [idx,dep] using kind,?_⟩
  intro flag
  have sf:s.indices 114016=0:=by rwa [idx] at flag
  have pricing (N:ℕ) (δ:ℝ) (hn:2≤N) (dom:p.n≤N) (tol:p.delta=δ/64) (hδ:0<δ) (small:δ≤1):(t:ℝ)≤B*ordinaryRate N δ:=by
    have shifted:=shifted_middle_rate hn (show 1≤p.n by have:=p.order;omega) dom hδ small
    rw [tol] at original
    change (t:ℝ)≤(J*7^12)*ordinaryRate N δ
    rw [mul_assoc]
    exact original.trans (mul_le_mul_of_nonneg_left shifted hJ.le)
  by_cases more:0<raw.indices 114013
  · obtain ⟨u,v,m,out,par,f,hm,e,z,run,done,relative,paid,_,positiveD,lt,second,sys,post,_,_,_,stage⟩:=
      positive (selectProgram pre) dep obs ctl scan hh acc sf (by simpa only [←idx] using more) pe ph sim clean
    obtain ⟨L,quant⟩:=quantities_of_positive_terminal positiveD (by have:=p.delta_positive;positivity)
      (by have:=p.delta_half;have:=p.delta_positive;linarith) sys post
    have cert:MiddlePositive p.n A p.delta (decodeOutput p.n out.memory):=⟨p,rfl,_,L,_,_,dep,rfl,positiveD,stage,quant⟩
    have selected:(if 0<raw.indices 114013 then plus else stop)=plus:=if_pos more
    obtain ⟨last,c,h,eq⟩:=choose_public_run (flag:=114013) A p.delta pre plus stop raw out trace halt dimword
      (by rw [selected];exact run) (by rw [selected];exact done)
    refine ⟨_,last,c,h,eq.symm ▸ stage.output,Or.inr (eq.symm ▸ cert),?_⟩
    intro N δ hn dom reduced tol hδ small
    have priced:=pricing N δ hn dom tol hδ small
    have reducedCost:=recursive_quartic_charge hn positiveD (lt.le.trans dom) reduced second hδ small hK.le
    have tol2:p.delta/64=δ/4096:=by rw [tol];ring
    unfold QuarticPaid at paid
    rw [tol2] at paid
    have childCost:(v:ℝ)≤20+(K*13^12)*ordinaryRate N δ:=by
      unfold ordinaryRate
      rw [←mul_assoc]
      linarith only [paid,reducedCost]
    have rc:=(Nat.cast_le (α:=ℝ)).mpr relative
    push_cast at rc
    have bill:=positive_middle_price hn dom hδ small priced (K:=K) (tc:=u) (by push_cast;linarith only [rc,childCost])
    exact bill.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold ordinaryRate;positivity))
  · have zero:s.indices 114013=0:=by rw [←idx];omega
    have agree:referenceOutput p.n A raw=referenceOutput p.n A s:=by
      simp only [referenceOutput,physicalB,physicalValues,physicalX,physicalW,mem,idx]
    obtain ⟨u,k,out,run,done,before,after,ok,_,mass,gap⟩:=empty pre obs acc zero trace halt agree
    have cert:MiddleEmpty p.n A p.delta (decodeOutput p.n out.memory):=⟨p,rfl,dep,rfl,acc,ok,mass,gap⟩
    have selected:(if 0<raw.indices 114013 then plus else stop)=stop:=if_neg more
    obtain ⟨last,c,h,eq⟩:=choose_public_run (flag:=114013) A p.delta pre plus stop raw out trace halt dimword
      (by rw [selected];exact run) (by rw [selected];exact done)
    refine ⟨_,last,c,h,eq.symm ▸ child_output_of_correct ok,Or.inl (eq.symm ▸ cert),?_⟩
    intro N δ hn dom reduced tol hδ small
    have bill:=empty_middle_price hn dom hδ small hY.le (pricing N δ hn dom tol hδ small) before after
    exact bill.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold ordinaryRate;positivity))
end NLARootDepthOne
end
