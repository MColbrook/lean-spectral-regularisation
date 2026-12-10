module

public import SpectralRegularisation.Implementation.RootAssemblyPricedRetainedFromMixedWork
public import SpectralRegularisation.Implementation.RootAssemblyPricedFrozenRootWork
public import SpectralRegularisation.Implementation.RootAssemblyPricedFrozenMiddleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
namespace NLARootBatch.MixedReference
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootLocalStagePotential
  NLARootIndividualReference NLARootRecurrentSelector NLARootGeneralGenerator NLAExternalUniformMatrixBackend
  NLARootDepthZero NLARootDepthOne NLARootDepthTwo NLARootAssemblyPrivateDescent
  NLARootInstalledPublication NLARootCubicMainLogRate
open scoped Matrix.Norms.L2Operator

def mixedPublicChoicePrice (J V : ℝ) : ℝ := 103*mainLogCoefficient 1 12+3*J+3*V

/-- A real ordinary prefix reaches either a retained scan or the frozen
installed data. The elapsed time is charged to its actual original input. -/
def PricedMixedPrefix (pre : Program) (depth : ℕ) (Paid : ℕ→ℝ→ℕ→Prop) : Prop :=
  ∀ (n : ℕ) (A : CMatrix n) (δ : ℝ),2^20≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (p : Parameters) (dim : p.n=n) (base : CMatrix p.n) (t : ℕ) (raw : MachineState),
      let B:=cast (congrArg CMatrix dim.symm) A
      p.depth=depth ∧ p.delta=δ ∧ accelerated p ∧
      execute pre t (initialState n A δ)=some raw ∧ Halted pre raw ∧ Paid n δ t ∧
      ((ObservedRetained p B base raw ∧ raw.indices 114016=0) ∨
       (∃ (scores : Fin p.n→ℝ) (flags : Finset (Fin p.n)),FrozenStop pre p B t raw scores flags ∧ raw.indices 114016=3))

theorem mixed_public_choice_root_clock {n t u : ℕ} {δ J V : ℝ} (n2 : 2≤n)
    (pos : 0<δ) (small : δ≤1) (first : (t:ℝ)≤J*ordinaryRate n δ)
    (last : (u:ℝ)≤V*ordinaryRate n δ) :
    (publicChoiceTicks n t u:ℝ)≤mixedPublicChoicePrice J V*ordinaryRate n δ := by
  have bound:=(Nat.cast_le (α:=ℝ)).mpr (upper_public_choice_ticks n t u)
  have poly:=parent_poly_clock n2 (le_refl n) pos small
  have rate:0≤ordinaryRate n δ:=by unfold ordinaryRate;positivity
  push_cast at bound
  unfold mixedPublicChoicePrice
  have main:=main_log_coefficient_positive 1 12 (by norm_num)
  nlinarith only [bound,poly,first,last,rate,mul_nonneg main.le rate]

theorem mixed_public_choice_parent_clock {n t u : ℕ} {η J V : ℝ}
    (first : ParentPrice J n η t) (last : ParentPrice V n η u) :
    ParentPrice (mixedPublicChoicePrice J V) n η (publicChoiceTicks n t u) := by
  intro N δ N2 dom reduced tol pos small
  have a:=first N δ N2 dom reduced tol pos small
  have b:=last N δ N2 dom reduced tol pos small
  have bound:=(Nat.cast_le (α:=ℝ)).mpr (upper_public_choice_ticks n t u)
  have poly:=parent_poly_clock N2 dom pos small
  have rate:0≤ordinaryRate N δ:=by unfold ordinaryRate;positivity
  push_cast at bound
  unfold mixedPublicChoicePrice
  have main:=main_log_coefficient_positive 1 12 (by norm_num)
  nlinarith only [bound,poly,a,b,rate,mul_nonneg main.le rate]

theorem root_completion_from_priced_mixed_prefix (pilot pre middle : Program) {J U : ℝ}
    (hJ : 0<J) (hU : 0<U)
    (solves : ∀ (d : ℕ) (B : CMatrix d) (η : ℝ),0<d → ‖B‖≤1 → 0<η → η<1/2 →
      ∃ (u : ℕ) (f : MachineState),execute middle u (initialState d B η)=some f ∧ Halted middle f ∧
        ParentPrice U d η u ∧ ChildOutput B η (decodeOutput d f.memory) ∧ MiddleAnswer d B η (decodeOutput d f.memory))
    (finish : PricedMixedPrefix pre 0 (fun n δ t=>(t:ℝ)≤J*ordinaryRate n δ)) :
    ∃ (batch : Program) (Z : ℝ),0<Z ∧ PricedRootBatchCompletion pilot batch Z := by
  obtain ⟨ret,V,hV,retained⟩:=publish_priced_retained_root pre middle hJ hU solves
  obtain ⟨frozen,W,hW,froze⟩:=publish_priced_frozen_root pre middle hJ hU solves
  let C:=max V W
  have cpos:0<C:=hV.trans_le (le_max_left _ _)
  have zpos:0<mixedPublicChoicePrice J C:=by
    have:=main_log_coefficient_positive 1 12 (by norm_num)
    unfold mixedPublicChoicePrice
    positivity
  refine ⟨choosePublic pre 114016 frozen ret,mixedPublicChoicePrice J C,zpos,?_⟩
  intro n A δ big norm pos half tp start ep hp flag
  obtain ⟨p,dim,base,t,raw,dep,tol,acc,run,halt,price,case⟩:=finish n A δ big norm pos half
  subst n
  subst δ
  have rate:0≤ordinaryRate p.n p.delta:=by unfold ordinaryRate;positivity
  have chosen:∃ u out,execute (if 0<raw.indices 114016 then frozen else ret) u (initialState p.n A p.delta)=some out ∧
      Halted (if 0<raw.indices 114016 then frozen else ret) out ∧ CorrectOutput A p.delta rootConstant (decodeOutput p.n out.memory) ∧
      (u:ℝ)≤C*ordinaryRate p.n p.delta ∧ raw.indices 0=p.n:=by
    rcases case with ⟨observed,zero⟩|⟨scores,flags,fixed,three⟩
    · obtain ⟨u,out,e,h,ok,paid⟩:=retained dep acc observed run halt price
      obtain ⟨j,v,b,r,s,obs,_,_,_,_,same⟩:=observed
      have ix:=congrArg MachineState.indices same
      have nw:raw.indices 0=p.n:=(congrFun ix 0).trans (obs.result.cache.stable.dimension.trans obs.scan_dimension)
      simp only [zero,lt_self_iff_false,ite_false]
      exact ⟨u,out,e,h,ok,paid.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) rate),nw⟩
    · obtain ⟨u,out,e,h,ok,paid⟩:=froze dep fixed price
      have high:0<raw.indices 114016:=by omega
      simp only [high,ite_true]
      exact ⟨u,out,e,h,ok,paid.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) rate),fixed.installed.dimension⟩
  obtain ⟨u,out,e,h,ok,paid,nw⟩:=chosen
  obtain ⟨f,ex,hh,same⟩:=choose_public_run (flag:=114016) A p.delta pre frozen ret raw out run halt nw e h
  have cost:=mixed_public_choice_root_clock p.order p.delta_positive (by have:=p.delta_half;linarith) price paid
  exact ⟨_,f,ex,hh,same.symm ▸ ok,cost⟩

theorem middle_completion_from_priced_mixed_prefix (pilot pre : Program) {J : ℝ} (hJ : 0<J)
    {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) (be : UniformBackend) {C : ℝ}
    (adopt : FastRetainedAdoption sch C) (finish : PricedMixedPrefix pre 1 (ParentPrice J)) :
    ∃ (batch : Program) (Z : ℝ),0<Z ∧ PricedMiddleBatchCompletion pilot batch Z := by
  obtain ⟨ret,V,hV,retained⟩:=publish_priced_retained_middle pre hJ sch hq be adopt
  obtain ⟨frozen,W,hW,froze⟩:=publish_priced_frozen_middle pre hJ sch hq be adopt
  let D:=max V W
  have dpos:0<D:=hV.trans_le (le_max_left _ _)
  have zpos:0<mixedPublicChoicePrice J D:=by
    have:=main_log_coefficient_positive 1 12 (by norm_num)
    unfold mixedPublicChoicePrice
    positivity
  refine ⟨choosePublic pre 114016 frozen ret,mixedPublicChoicePrice J D,zpos,?_⟩
  intro n A δ big norm pos half tp start ep hp flag
  obtain ⟨p,dim,base,t,raw,dep,tol,acc,run,halt,price,case⟩:=finish n A δ big norm pos half
  subst n
  subst δ
  have chosen:∃ u out,execute (if 0<raw.indices 114016 then frozen else ret) u (initialState p.n A p.delta)=some out ∧
      Halted (if 0<raw.indices 114016 then frozen else ret) out ∧ ChildOutput A p.delta (decodeOutput p.n out.memory) ∧
      LargeAnswer p.n A p.delta (decodeOutput p.n out.memory) ∧ ParentPrice D p.n p.delta u ∧ raw.indices 0=p.n:=by
    rcases case with ⟨observed,zero⟩|⟨scores,flags,fixed,three⟩
    · obtain ⟨u,out,e,h,ok,large,paid⟩:=retained dep acc observed run halt price
      obtain ⟨j,v,b,r,s,obs,_,_,_,_,same⟩:=observed
      have ix:=congrArg MachineState.indices same
      have nw:raw.indices 0=p.n:=(congrFun ix 0).trans (obs.result.cache.stable.dimension.trans obs.scan_dimension)
      simp only [zero,lt_self_iff_false,ite_false]
      exact ⟨u,out,e,h,ok,large,parent_price_mono (le_max_left _ _) paid,nw⟩
    · obtain ⟨u,out,e,h,ok,large,paid⟩:=froze dep fixed price
      have high:0<raw.indices 114016:=by omega
      simp only [high,ite_true]
      exact ⟨u,out,e,h,ok,large,parent_price_mono (le_max_right _ _) paid,fixed.installed.dimension⟩
  obtain ⟨u,out,e,h,ok,large,paid,nw⟩:=chosen
  obtain ⟨f,ex,hh,same⟩:=choose_public_run (flag:=114016) A p.delta pre frozen ret raw out run halt nw e h
  exact ⟨_,f,ex,hh,same.symm ▸ ok,same.symm ▸ large,mixed_public_choice_parent_clock price paid⟩
#print axioms mixed_public_choice_root_clock
#print axioms mixed_public_choice_parent_clock
#print axioms root_completion_from_priced_mixed_prefix
#print axioms middle_completion_from_priced_mixed_prefix
end NLARootBatch.MixedReference
end
