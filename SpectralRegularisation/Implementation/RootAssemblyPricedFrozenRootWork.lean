module

public import SpectralRegularisation.Implementation.RootAssemblyFrozenOrdinaryPositiveWork
public import SpectralRegularisation.Implementation.RootAssemblyFrozenZeroPublicationWork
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

/-- A physical batch prefix that reaches the frozen correction endpoint at depth
zero can publish all seven clauses using its fixed priced middle solver. -/
theorem publish_priced_frozen_root (pre middle:Program) {J U:ℝ} (hJ:0<J) (hU:0<U)
    (solves:∀ (d:ℕ) (B:CMatrix d) (η:ℝ),0<d → ‖B‖≤1 → 0<η → η<1/2 →
      ∃ (u:ℕ) (f:MachineState),execute middle u (initialState d B η)=some f ∧ Halted middle f ∧
        ParentPrice U d η u ∧ ChildOutput B η (decodeOutput d f.memory) ∧ MiddleAnswer d B η (decodeOutput d f.memory)):
    ∃ (code:Program) (V:ℝ),0<V ∧ ∀ {p:Parameters} {A:CMatrix p.n} {t:ℕ} {s:MachineState} {scores:Fin p.n→ℝ} {flags:Finset (Fin p.n)},
      p.depth=0 → FrozenStop pre p A t s scores flags → (t:ℝ)≤J*ordinaryRate p.n p.delta →
      ∃ (ticks:ℕ) (out:MachineState),execute code ticks (initialState p.n A p.delta)=some out ∧ Halted code out ∧
        CorrectOutput A p.delta rootConstant (decodeOutput p.n out.memory) ∧ (ticks:ℝ)≤V*ordinaryRate p.n p.delta:=by
  obtain ⟨suffix,Y,hY,empty⟩:=publish_frozen_zero
  let plus:=correctedPublication (selectProgram pre) middle
  let stop:=sequenceProgram (fixedProgram pre) suffix
  let V:=max (positiveMiddlePrice J U) (emptyMiddlePrice J Y)
  have hP:0<positiveMiddlePrice J U:=by
    unfold positiveMiddlePrice
    have:=main_log_coefficient_positive 1 12 (by norm_num)
    positivity
  refine ⟨choosePublic pre 114013 plus stop,V,hP.trans_le (le_max_left _ _),?_⟩
  intro p A t s scores flags dep F original
  have rr:0≤ordinaryRate p.n p.delta:=by unfold ordinaryRate;positivity
  have top:p.delta≤1:=by linarith only [p.delta_half]
  by_cases more:0<s.indices 114013
  · have has:0<flags.card:=by rwa [F.installed.count] at more
    obtain ⟨u,v,m,out,par,f,hm,e,z,run,done,relative,paid,count,positiveD,lt,reduced,_,sys,post,_,stage⟩:=
      publish_frozen_ordinary_positive middle (ParentPrice U) MiddleAnswer solves pre F has
    have selected:(if 0<s.indices 114013 then plus else stop)=plus:=if_pos more
    obtain ⟨last,c,h,eq⟩:=choose_public_run (flag:=114013) A p.delta pre plus stop s out F.run F.halt F.installed.dimension
      (by rw [selected];exact run) (by rw [selected];exact done)
    have childCost:=paid p.n p.delta p.order lt.le (reduced dep) rfl p.delta_positive top
    have ub:U≤U*13^12:=le_mul_of_one_le_right hU.le (by norm_num)
    have cu:=childCost.trans (mul_le_mul_of_nonneg_right ub rr)
    have rc:=(Nat.cast_le (α:=ℝ)).mpr relative
    push_cast at rc
    have bill:=positive_middle_price p.order (le_refl p.n) p.delta_positive top original (K:=U) (tc:=u)
      (by push_cast;linarith only [rc,cu])
    have ok:=correct_from_middle_answer dep stage positiveD sys post
    have full:=correct_coefficient p.delta_positive (le_max_right ((2:ℝ)^100) threeStageConstant) ok
    exact ⟨_,last,c,h,eq.symm ▸ full,bill.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) rr)⟩
  · have zero:flags.card=0:=by rw [F.installed.count] at more;omega
    obtain ⟨u,k,out,run,done,before,after,ok,_,_,_⟩:=empty pre F.installed F.normalized F.accelerated zero F.run F.halt
    have selected:(if 0<s.indices 114013 then plus else stop)=stop:=if_neg more
    obtain ⟨last,c,h,eq⟩:=choose_public_run (flag:=114013) A p.delta pre plus stop s out F.run F.halt F.installed.dimension
      (by rw [selected];exact run) (by rw [selected];exact done)
    have bill:=empty_middle_price p.order (le_refl p.n) p.delta_positive top hY.le original before after
    have full:=correct_coefficient p.delta_positive (le_max_left ((2:ℝ)^100) threeStageConstant) ok
    exact ⟨_,last,c,h,eq.symm ▸ full,bill.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) rr)⟩
end NLARootDepthZero
end
