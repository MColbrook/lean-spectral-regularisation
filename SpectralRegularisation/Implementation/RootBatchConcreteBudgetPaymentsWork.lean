module

public import SpectralRegularisation.Implementation.RootAssemblyMeasuredFinalScoredCommitWork
public import SpectralRegularisation.Implementation.RootAssemblyMeasuredPolynomialStoppedRankWork
public import SpectralRegularisation.Implementation.RootBatchReferencePricedScoredRankReturnWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCandidateFrontierAfterAnchorWork
public import SpectralRegularisation.Implementation.RootAssemblyFullChallengeWithSelectedRowsWork
public import SpectralRegularisation.Implementation.RootBatchRoundedUniformTariffsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTauRealBoundWork
public import SpectralRegularisation.Implementation.RootBatchStoppedSourceFullRateWork

@[expose] public section
noncomputable section
namespace NLARootBatch.MixedReference
open NLARootLocalStagePotential
theorem phase_main_le (p:Parameters):(p.n:ℝ)^(1+545/576:ℝ)*(p.L:ℝ)^11≤phaseScale p:=by
  dsimp only [phaseScale]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
theorem pay_measured_part (p:Parameters)(C Z:ℝ)(non:0≤C)(coeff:Z≤C)(t:ℕ)
    (time:(t:ℝ)≤Z*(p.n:ℝ)^(1+545/576:ℝ)*(p.L:ℝ)^11):t≤roundedPhase p C:=by
  apply ceil_phase_dominates
  calc (t:ℝ)≤Z*((p.n:ℝ)^(1+545/576:ℝ)*(p.L:ℝ)^11):=by linarith only [time]
       _≤C*((p.n:ℝ)^(1+545/576:ℝ)*(p.L:ℝ)^11):=mul_le_mul_of_nonneg_right coeff (by positivity)
       _≤C*phaseScale p:=mul_le_mul_of_nonneg_left (phase_main_le p) non
theorem pay_measured_signed (p:Parameters)(C Z:ℝ)(coeff:Z≤C)(t:ℕ)
    (time:(t:ℝ)≤Z*phaseScale p):t≤roundedPhase p C:=
  ceil_phase_dominates p C t (time.trans (mul_le_mul_of_nonneg_right coeff (le_trans zero_le_one (phase_scale_positive p))))
theorem pay_reference_setup_or_exit (p:Parameters)(C D Z:ℝ)(non:0≤Z)(pc:Z≤C)(bc:Z≤D)(t:ℕ)
    (phase:(t:ℝ)≤Z*(paperK p.n:ℝ)*(p.n:ℝ)^(1+545/576:ℝ)*(p.L:ℝ)^11)
    (last:(t:ℝ)≤Z*finalScale p) : t≤roundedFinal p C D ∧ t≤paperK p.n*roundedPhase p C:=by
  have final0:0≤finalScale p:=(le_trans zero_le_one (phase_scale_positive p)).trans (phase_scale_le_final_scale p)
  refine ⟨ceil_final_dominates p C D t (last.trans (mul_le_mul_of_nonneg_right bc final0)),?_⟩
  have round:C*phaseScale p≤(roundedPhase p C:ℝ):=by
    unfold roundedPhase
    push_cast
    linarith only [Nat.le_ceil (C*phaseScale p)]
  have paid:Z*((p.n:ℝ)^(1+545/576:ℝ)*(p.L:ℝ)^11)≤(roundedPhase p C:ℝ):=
    ((mul_le_mul_of_nonneg_left (phase_main_le p) non).trans (mul_le_mul_of_nonneg_right pc (le_trans zero_le_one (phase_scale_positive p)))).trans round
  have ans:=mul_le_mul_of_nonneg_left paid (Nat.cast_nonneg (paperK p.n) (α:=ℝ))
  have final:(t:ℝ)≤(paperK p.n:ℝ)*(roundedPhase p C:ℝ):=by linarith only [phase,ans]
  exact_mod_cast final
end NLARootBatch.MixedReference
end
