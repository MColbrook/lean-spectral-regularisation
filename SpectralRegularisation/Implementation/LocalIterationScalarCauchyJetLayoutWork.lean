module

public import SpectralRegularisation.Implementation.LocalIterationScalarCauchyJetProgramWork
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyEvaluationDataWork
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyEvaluationMetadataWork

@[expose] public section

/-! Attributed reuse of the weighted-tree coefficient layouts and degree
caps. The external interpolation-node evaluation code is not executed by
this consumer; only its general polynomial/layout lemmas are reused. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationScalarCauchyJetLayout
open Polynomial NLALocalIterationScalarCauchyJetProgram

def denominatorSource (n B : ℕ) : ℕ :=
  NLAFFTClientScalarCauchyEvaluationMetadata.denominatorSource 32 n B
def numeratorSource (n B : ℕ) : ℕ :=
  NLAFFTClientScalarCauchyEvaluationMetadata.numeratorSource 32 n B

theorem source_spans (n B : ℕ) :
    denominatorSource n B+2*capacity n ≤ numeratorEnd n B ∧
      numeratorSource n B+2*capacity n ≤ numeratorEnd n B :=
  NLAFFTClientScalarCauchyEvaluationData.root_table_ends 32 n B

theorem numerator_degree (n : ℕ) (points a b : ℕ → ℂ) :
    (NLAScalarCauchyNumeratorAlgebra.numerator n points a b).degree < (capacity n:WithBot ℕ) :=
  NLAFFTClientScalarCauchyEvaluationData.numerator_degree n points a b

theorem denominator_degree (n : ℕ) (points : ℕ → ℂ) :
    (NLAPolynomialInterpolationAlgebra.pointProduct n points).degree < (capacity n:WithBot ℕ) :=
  NLAFFTClientScalarCauchyEvaluationData.denominator_degree n points

theorem numeratorEnd_ge (n B : ℕ) : B ≤ numeratorEnd n B := by
  have h:=NLAFFTClientScalarCauchyNumeratorSetup.endAddress_ge 32 n B
  unfold NLAFFTClientScalarCauchyNumeratorSetup.treeBase at h
  exact (by omega : B ≤ NLAFFTClientScalarCauchyNumeratorSetup.endAddress 32 n B)

end NLALocalIterationScalarCauchyJetLayout
end
