module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPrologGeometryWork

@[expose] public section

/-! Every physical flag store and early row copy is separate from the
late normalized vector/temporary, including all zero dimensions. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorUpdateGeometry
open NLALocalIterationLowNumeratorLayout

theorem projection_before_normalized (d r F : ℕ) :
    NLALocalIterationLowNumeratorLayout.projection d r F+2*r <= NLALocalIterationLowNumeratorLayout.normalized d r F := by
  unfold NLALocalIterationLowNumeratorLayout.normalized NLALocalIterationLowNumeratorLayout.residual
    sumVector basisPlain transposeBuffer
  omega

theorem norm_flag_before_projection (d r F j : ℕ) (hj : j < r) :
    NLALocalIterationLowNumeratorLayout.norms d r F+j < NLALocalIterationLowNumeratorLayout.projection d r F := by
  have h:=projection_norm_gap d r F
  omega

theorem normalized_copy_gaps (d r F j : ℕ) (hj : j < r) :
    NLALocalIterationLowNumeratorLayout.normalized d r F+2*d <= normalizedStar d r F ∧
    basisStar d r F+2*(j*d)+2*d <= normalizedStar d r F := by
  refine ⟨Nat.le_refl _,?_⟩
  have h:=NLALocalIterationLowAdjointGeometry.row_end d r (basisStar d r F) j hj
  unfold normalizedStar NLALocalIterationLowNumeratorLayout.normalized NLALocalIterationLowNumeratorLayout.residual
    sumVector basisPlain transposeBuffer NLALocalIterationLowNumeratorLayout.projection
    NLALocalIterationLowNumeratorLayout.input norms coefficientStar at *
  ring_nf at h ⊢
  omega

theorem coefficient_copy_gaps (d r F j : ℕ) (hj : j < r) :
    NLALocalIterationLowNumeratorLayout.projection d r F+2*r <= coefficientTempStar d r F ∧
    coefficientStar d r F+2*(j*r)+2*r <= coefficientTempStar d r F := by
  constructor
  · unfold coefficientTempStar normalizedStar NLALocalIterationLowNumeratorLayout.normalized
      NLALocalIterationLowNumeratorLayout.residual sumVector basisPlain transposeBuffer
    omega
  · have h:=NLALocalIterationLowAdjointGeometry.row_end r r (coefficientStar d r F) j hj
    unfold coefficientTempStar normalizedStar NLALocalIterationLowNumeratorLayout.normalized
      NLALocalIterationLowNumeratorLayout.residual sumVector basisPlain transposeBuffer
      NLALocalIterationLowNumeratorLayout.projection NLALocalIterationLowNumeratorLayout.input norms at *
    ring_nf at h ⊢
    omega

end NLALocalIterationLowNumeratorUpdateGeometry
end
