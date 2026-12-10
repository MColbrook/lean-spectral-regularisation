module

public import SpectralRegularisation.Implementation.RootAssemblyQRPrefixCertificateWork
public import SpectralRegularisation.Implementation.RootAssemblyQRPreviousGramWork
public import SpectralRegularisation.Implementation.RootBatchQRGramPrecisionWork
public import SpectralRegularisation.Implementation.RootBatchQRColumnMagnitudeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.TriangularPreparation ContinuousLinearMap
open scoped Matrix.Norms.L2Operator InnerProduct

/-- Each true triangular column, and hence each packed R coefficient, is bounded by four. -/
theorem triangular_entry_of_prefix {n : ℕ} (order : 1 ≤ n) {x : Fin n → EuclideanSpace ℂ (Fin n)}
    (b : Fin n → ℕ) (positive : ∀ j, 1 ≤ b j) (budget : ∀ j, (2*n)^4 ≤ 2^(b j))
    {Q R : CMatrix n} (normalized : ∀ j, ‖x j‖ ≤ 1) (cert : QRPrefix le_rfl x b Q R) :
    ∀ i j : Fin n, ‖R i j‖ ≤ 4 := by
  have gram := qr_upper_gram_small order Q b budget (fun i j h => by
    simpa [coefficientIndex,columnAccuracy,groupScale,one_div] using cert.gram i j h)
  have small : ‖(columnMap Q)† ∘L columnMap Q-ContinuousLinearMap.id ℂ _‖ ≤ 1/2 := by
    rw [columnMap_gram,Matrix.l2_opNorm_toEuclideanCLM]
    linarith only [gram]
  intro i j
  let r : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun k => R k j)
  have product : columnMap Q r = rebuiltColumn Q R j := by
    ext h
    change (Q *ᵥ (fun k => R k j)) h = (Q*R) h j
    rfl
  have reconstruction : ‖columnMap Q r - x j‖ ≤ 1/4 := by
    rw [product]
    exact le_trans (by simpa [coefficientIndex,columnAccuracy,one_div,groupScale] using cert.reconstruction j)
      (dyadic_column_error_at_most_quarter (b j) (positive j))
  exact (PiLp.norm_apply_le r i).trans (qr_column_norm_bound (columnMap Q) r (x j) small (normalized j) reconstruction)
end NLARootMixedQR
end
