module

public import SpectralRegularisation.Implementation.RootTerminalLoopScanWork
public import SpectralRegularisation.Implementation.RootTerminalLoopSpectrumWork
public import SpectralRegularisation.Implementation.RootRecurrentIntrinsicScoreWork
public import SpectralRegularisation.Implementation.RootInstalledRetainedBudgetWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionDecisionMathWork

@[expose] public section

/-! Extend the all-retained argument of RootAssemblyFirstReturnWork to the
reference produced by the first nontrivial individual correction. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootInstalledReturnAnalysis NLARootLiteralFirstSelection
open scoped Matrix.Norms.L2Operator BigOperators

theorem correct_after_raw_zero_count {p : Parameters} (A B X W : CMatrix p.n) (v : Fin p.n→ℂ)
    {r : MachineState}
    (dimension : r.indices 0=p.n)
    (threshold : r.registers 114001=if p.n<1048576 then Qterm p else Q p)
    (close : ‖B-A‖<p.delta) (bounded : ‖B‖≤2)
    (wx : W*X=1) (xw : X*W=1) (diag : B=X*diagonal v*W) (inj : Function.Injective v)
    (score : ∀ i : Fin p.n,NLAIndividualReferenceSelector.score r i=(‖basisProjector X W i‖ /
      NLASpectralBounds.nearestGap v i)^2) (zero : NLAIndividualReferenceSelector.badCount r=0) :
    CorrectOutput A p.delta ((2:ℝ)^100) ⟨B-A,v,X,W⟩ := by
  let q:=r.registers 114001
  have hN : (1:ℝ)≤p.n:=by exact_mod_cast (show 1≤p.n from (by omega : 1≤2).trans p.order)
  have hr:=p.radius_positive
  have hq : 0≤q:=by
    change 0≤r.registers 114001; rw [threshold]
    split_ifs <;> dsimp [Qterm,Q,M] <;> positivity
  have upper : q≤(2:ℝ)^25*p.n/p.radius:=by
    change r.registers 114001≤_;rw [threshold];split_ifs
    · dsimp [Qterm];gcongr;linarith
    · dsimp [Q,M];apply le_of_eq;ring
  have norms (i : Fin p.n) : ‖v i‖≤2:=by
    have root:=(isRoot_of_diagonalization_iff B X W v wx diag _).mpr ⟨i,rfl⟩
    exact (NLASpectralBounds.charpoly_root_norm_le_matrix_norm B _ root).trans bounded
  have all (i : Fin p.n) : ‖basisProjector X W i‖≤q*NLASpectralBounds.nearestGap v i:=by
    have pass:=bad_zero_all r zero i (by rw [dimension];exact i.isLt)
    rw [score i] at pass
    have gp:=(NLASpectralBounds.nearestGap_positive_attained_minimum v inj i
      (NLASpectralBounds.fin_has_other_index p.order i)).1
    exact (div_le_iff₀ gp).mp ((sq_le_sq₀ (div_nonneg (norm_nonneg _) gp.le) hq).mp pass)
  have cond : eigenbasisConditionNumber B≤4*(p.n:ℝ)*q:=by
    apply (conditionNumber_le_sum_projector_norms B X W v xw wx diag).trans
    calc
      (∑ i,‖basisProjector X W i‖)≤∑ _i : Fin p.n,q*4:=by
        apply Finset.sum_le_sum;intro i _
        obtain ⟨_,⟨j,_,hit⟩,_⟩:=NLASpectralBounds.nearestGap_positive_attained_minimum v inj i
          (NLASpectralBounds.fin_has_other_index p.order i)
        apply (all i).trans
        apply mul_le_mul_of_nonneg_left _ hq
        rw [hit]
        exact (norm_sub_le _ _).trans (by linarith only [norms i,norms j])
      _=4*(p.n:ℝ)*q:=by simp;ring
  obtain ⟨gap,⟨i,j,ne,eq⟩,_⟩:=spectralGap_is_positive_minimum p.order B X W v wx diag inj
  have near:=(NLASpectralBounds.nearestGap_positive_attained_minimum v inj i
    (NLASpectralBounds.fin_has_other_index p.order i)).2.2 j ne.symm
  have inv : 1/spectralGap B≤q:=(div_le_iff₀ gap).mpr (by
    rw [eq];exact (one_le_basisProjector_norm X W wx i).trans ((all i).trans (mul_le_mul_of_nonneg_left near hq)))
  have ratio : eigenbasisConditionNumber B/spectralGap B≤(2:ℝ)^100*((p.n:ℝ)/p.delta)^(20/3:ℝ):=by
    calc
      _=eigenbasisConditionNumber B*(1/spectralGap B):=by ring
      _≤(4*(p.n:ℝ)*q)*q:=mul_le_mul cond inv (by positivity) (by positivity)
      _=4*(p.n:ℝ)*q^2:=by ring
      _≤_:=all_retained_budget p q hq upper
  change ‖B-A‖<p.delta ∧ _ ∧ _ ∧ _ ∧ A+(B-A)=_ ∧ 0<spectralGap (A+(B-A)) ∧ _≤_
  rw [show A+(B-A)=B by abel]
  exact ⟨close,inj,xw,
    wx,diag,gap,ratio⟩

end NLARootIndividualReference
end

noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootTerminalDirection
  NLARootIndividualReference NLAIndividualReferenceSelector NLARootRecurrentSelector
  NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator

theorem loop_zero_correct {p : Parameters} {A base trial proxy : CMatrix p.n} {j : ℕ} {b r s : MachineState}
    (seed : TerminalSeed p A base) (ledger : TerminalLedger p base j ⟨physicalB p.n b,physicalE p.n b⟩)
    (m : Materialized p trial proxy b) (h : LoopScan p b r s) (small : p.n<1048576)
    (zero : s.indices 114013=0) :
    CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A s) := by
  obtain ⟨_,close,bounded,_,_⟩:=terminal_ledger_window seed ledger
  have good:=correct_after_raw_zero_count A (physicalB p.n b) (physicalX p.n b) (physicalW p.n b)
    (physicalValues p.n b) h.raw_dimension (by rw [if_pos small];exact h.threshold)
    (by linarith only [close,p.delta_positive]) bounded.le m.left_inverse m.right_inverse m.diagonalization m.injective
    h.scores (h.raw_bad.symm.trans zero)
  obtain ⟨bb,_,xx,ww,vv⟩:=read_after_selector h.frame h.spans
  simpa only [referenceOutput,bb,xx,ww,vv] using good
#print axioms loop_zero_correct
end NLARootTerminalContinuation
end
