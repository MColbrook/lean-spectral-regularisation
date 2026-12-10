module

public import SpectralRegularisation.Implementation.RootBatchGramRowEstimatesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch

/-- The truncated feature vector and the rounded Gram contraction each have
their own error. The reference scale may be zero. -/
theorem square_estimate_with_tail {P t value : ℝ} (p0 : 0≤P) (t0 : 0≤t)
    (tail : |t-P|≤P/1000) (rounding : |value-t^2|≤P^2/1000) : squaredNormEstimate value P := by
  obtain ⟨ta,tb⟩:=abs_le.mp tail
  obtain ⟨ra,rb⟩:=abs_le.mp rounding
  have lo : (999/1000:ℝ)*P≤t:=by linarith only [ta]
  have hi : t≤(1001/1000:ℝ)*P:=by linarith only [tb]
  have a:=pow_le_pow_left₀ (mul_nonneg (by norm_num) p0) lo 2
  have b:=pow_le_pow_left₀ t0 hi 2
  unfold squaredNormEstimate
  exact ⟨by nlinarith only [a,ra,sq_nonneg P],by nlinarith only [b,rb,sq_nonneg P]⟩

theorem square_estimate_of_vector_error {E : Type*} [SeminormedAddCommGroup E] (x y : E) (value : ℝ)
    (error : ‖x-y‖≤‖x‖/1000) (rounding : |value-‖y‖^2|≤‖x‖^2/1000) :
    squaredNormEstimate value ‖x‖ := by
  apply square_estimate_with_tail (norm_nonneg _) (norm_nonneg _) _ rounding
  exact (by simpa only [abs_sub_comm ‖y‖ ‖x‖] using (abs_norm_sub_norm_le x y) : |‖y‖-‖x‖|≤‖x-y‖).trans error

end NLARootBatch
end
