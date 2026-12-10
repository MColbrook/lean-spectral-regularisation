module

public import SpectralRegularisation.Implementation.RootAssemblyPricedMixedPublicCompletionsWork
public import SpectralRegularisation.Implementation.RootAssemblyOrdinaryMixedActionsWork
public import SpectralRegularisation.Implementation.RootBatchSelectedRowOuterClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000
namespace NLARootBatch.MixedReference
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootLocalStagePotential
  NLARootIndividualReference NLARootRecurrentSelector NLARootGeneralGenerator NLAExternalUniformMatrixBackend
  NLARootDepthZero NLARootDepthOne NLARootDepthTwo NLARootAssemblyPrivateDescent
  NLARootInstalledPublication NLARootCubicMainLogRate NLARootGlobalExponentBudget
open scoped Matrix.Norms.L2Operator

theorem priced_root_prefix_with_selected_rows_from_batch_actions {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R)
    (hq : 2≤q) (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C) :
    ∃ entry : Program,∀ (batch : Program) (phase bill : Parameters→ℝ) (P B : ℝ),0≤P → 0≤B →
      (∀ p,0≤phase p ∧ 0≤bill p) →
      (∀ (p : Parameters) (A base : CMatrix p.n),p.depth=0 → accelerated p → BatchAction batch p A base (phase p) (bill p)) →
      (∀ p : Parameters,p.depth=0 → accelerated p → phase p≤P*((p.n:ℝ)^(1+localOverheadExponent)+(p.n:ℝ)*(paperM p.n p.depth:ℝ))*(p.L:ℝ)^11) →
      (∀ p : Parameters,p.depth=0 → accelerated p → bill p≤B*(p.n:ℝ)^3*(p.L:ℝ)^12) →
      ∃ J : ℝ,0<J ∧ PricedMixedPrefix (mixedOrdinary entry sch be batch) 0 (fun n δ t=>(t:ℝ)≤J*ordinaryRate n δ) := by
  obtain ⟨entry,K,hK,runs⟩:=ordinary_mixed_from_actions 0 (by decide) sch hq be adopt
  refine ⟨entry,?_⟩
  intro batch phase bill P B hP hB non actions phases bills
  let a:=compactedBodyCoefficient q R be C
  let I:=individualOuterCoefficient a
  let H:=selectedRowOuterCoefficient I P B
  let J:=K+mainLogCoefficient H 12
  have a0:0≤a:=(compacted_body_coefficient_positive q R be C).le
  have i0:0<I:=(individual_outer_coefficient_positive a a0)
  have h0:0<H:=by
    have:=i0.trans_le (le_max_left I (2*P))
    dsimp [H,selectedRowOuterCoefficient,mixedPhaseOuterCoefficient]
    positivity
  have j0:0<J:=by
    have:=main_log_coefficient_positive H 12 h0
    dsimp [J];positivity
  refine ⟨J,j0,?_⟩
  intro n A δ big norm pos half
  obtain ⟨p,dim,base,t,raw,dep,tol,level,run,halt,clock,result⟩:=
    runs batch phase bill non actions n A δ big norm pos half
  subst n
  subst δ
  have acc:accelerated p:=⟨by omega,big⟩
  have ic:individualBill q R be C p≤I*(p.n:ℝ)^2*(p.L:ℝ)^11:=by
    simpa only [individualBill,I,a] using actual_individual_bill_outer_bound a a0 p
  have suffix:=depth_zero_mixed_with_selected_rows_main_log p acc dep I P B (individualBill q R be C p)
    (phase p) (bill p) i0.le hP hB ic (phases p dep acc) (bills p dep acc) level
  have paid:(t:ℝ)≤J*ordinaryRate p.n p.delta:=by
    change (t:ℝ)≤(K+mainLogCoefficient H 12)*ordinaryRate p.n p.delta
    change _≤mainLogCoefficient H 12*ordinaryRate p.n p.delta at suffix
    dsimp only [ordinaryRate] at suffix ⊢
    nlinarith only [clock,suffix]
  exact ⟨p,rfl,base,t,raw,dep,rfl,acc,run,halt,paid,result⟩

theorem priced_middle_prefix_with_selected_rows_from_batch_actions {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R)
    (hq : 2≤q) (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C) :
    ∃ entry : Program,∀ (batch : Program) (phase bill : Parameters→ℝ) (P B : ℝ),0≤P → 0≤B →
      (∀ p,0≤phase p ∧ 0≤bill p) →
      (∀ (p : Parameters) (A base : CMatrix p.n),p.depth=1 → accelerated p → BatchAction batch p A base (phase p) (bill p)) →
      (∀ p : Parameters,p.depth=1 → accelerated p → phase p≤P*((p.n:ℝ)^(1+localOverheadExponent)+(p.n:ℝ)*(paperM p.n p.depth:ℝ))*(p.L:ℝ)^11) →
      (∀ p : Parameters,p.depth=1 → accelerated p → bill p≤B*(p.n:ℝ)^3*(p.L:ℝ)^12) →
      ∃ J : ℝ,0<J ∧ PricedMixedPrefix (mixedOrdinary entry sch be batch) 1 (ParentPrice J) := by
  obtain ⟨entry,K,hK,runs⟩:=ordinary_mixed_from_actions 1 (by decide) sch hq be adopt
  refine ⟨entry,?_⟩
  intro batch phase bill P B hP hB non actions phases bills
  let a:=compactedBodyCoefficient q R be C
  let I:=individualOuterCoefficient a
  let H:=selectedRowOuterCoefficient I P B
  let J:=K*7^12+mainLogCoefficient (H*7^12) 12
  have a0:0≤a:=(compacted_body_coefficient_positive q R be C).le
  have i0:0<I:=individual_outer_coefficient_positive a a0
  have h0:0<H:=by
    have:=i0.trans_le (le_max_left I (2*P))
    dsimp [H,selectedRowOuterCoefficient,mixedPhaseOuterCoefficient]
    positivity
  have j0:0<J:=by
    have:=main_log_coefficient_positive (H*7^12) 12 (by positivity)
    dsimp [J];positivity
  refine ⟨J,j0,?_⟩
  intro n A δ big norm pos half
  obtain ⟨p,dim,base,t,raw,dep,tol,level,run,halt,clock,result⟩:=
    runs batch phase bill non actions n A δ big norm pos half
  subst n
  subst δ
  have acc:accelerated p:=⟨by omega,big⟩
  have ic:individualBill q R be C p≤I*(p.n:ℝ)^2*(p.L:ℝ)^11:=by
    simpa only [individualBill,I,a] using actual_individual_bill_outer_bound a a0 p
  have paid:ParentPrice J p.n p.delta t:=by
    intro N δ N2 dom reduced tol positive small
    have suffix:=depth_one_mixed_with_selected_rows_parent_log p acc dep I P B (individualBill q R be C p)
      (phase p) (bill p) i0.le hP hB ic (phases p dep acc) (bills p dep acc) level
      N δ N2 dom reduced tol positive small
    have prefixCharge:K*ordinaryRate p.n p.delta≤(K*7^12)*ordinaryRate N δ:=by
      rw [tol]
      have h:=mul_le_mul_of_nonneg_left (shifted_middle_rate N2
        (show 1≤p.n by have:=p.order;omega) dom positive small) hK.le
      simpa only [mul_assoc] using h
    change (t:ℝ)≤(K*7^12+mainLogCoefficient (H*7^12) 12)*ordinaryRate N δ
    change _≤mainLogCoefficient (H*7^12) 12*ordinaryRate N δ at suffix
    dsimp only [ordinaryRate] at prefixCharge suffix ⊢
    nlinarith only [clock,prefixCharge,suffix]
  exact ⟨p,rfl,base,t,raw,dep,rfl,acc,run,halt,paid,result⟩
#print axioms priced_root_prefix_with_selected_rows_from_batch_actions
#print axioms priced_middle_prefix_with_selected_rows_from_batch_actions
end NLARootBatch.MixedReference
end
