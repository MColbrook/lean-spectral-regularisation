module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCoreWork

@[expose] public section

/-! Exact concrete spans for the projection and residual calls. These
Nat inequalities include every zero dimension and use no source values. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorPrologGeometry
open NLALocalIterationLowNumeratorLayout

theorem dot_gaps (d r F : ℕ) :
    basisStar d r F+2*r*d <= NLALocalIterationLowNumeratorLayout.projection d r F ∧
    NLALocalIterationLowNumeratorLayout.input d r F+2*d*1 <= NLALocalIterationLowNumeratorLayout.projection d r F := by
  constructor
  · unfold NLALocalIterationLowNumeratorLayout.projection NLALocalIterationLowNumeratorLayout.input
      norms coefficientStar basisStar reserve
    ring_nf
    omega
  · unfold NLALocalIterationLowNumeratorLayout.projection
    omega

theorem sum_gaps (d r F : ℕ) :
    basisPlain d r F+2*d*r <= sumVector d r F ∧
    NLALocalIterationLowNumeratorLayout.projection d r F+2*r*1 <= sumVector d r F := by
  constructor
  · unfold sumVector
    ring_nf <;> omega
  · unfold sumVector basisPlain transposeBuffer
    omega

theorem subtraction_gaps (d r F : ℕ) :
    NLALocalIterationLowNumeratorLayout.input d r F+2*d <= NLALocalIterationLowNumeratorLayout.residual d r F ∧
    sumVector d r F+2*d <= NLALocalIterationLowNumeratorLayout.residual d r F := by
  constructor
  · unfold NLALocalIterationLowNumeratorLayout.residual sumVector basisPlain transposeBuffer
      NLALocalIterationLowNumeratorLayout.projection
    omega
  · exact Nat.le_refl _

theorem basis_before_input (d r F : ℕ) :
    basisStar d r F+2*r*d <= NLALocalIterationLowNumeratorLayout.input d r F := by
  unfold NLALocalIterationLowNumeratorLayout.input norms coefficientStar
  ring_nf
  omega

theorem frontier_before_basis (d r F : ℕ) : F <= basisStar d r F := by
  unfold basisStar reserve
  omega

theorem prolog_range (d r F : ℕ) :
    F <= NLALocalIterationLowNumeratorLayout.input d r F ∧
    NLALocalIterationLowNumeratorLayout.residual d r F+2*d <= F+NLALocalIterationLowNumeratorInitializationProgram.arenaWords d r := by
  constructor
  · unfold NLALocalIterationLowNumeratorLayout.input norms coefficientStar basisStar reserve
    omega
  · unfold NLALocalIterationLowNumeratorLayout.residual sumVector basisPlain transposeBuffer
      NLALocalIterationLowNumeratorLayout.projection NLALocalIterationLowNumeratorLayout.input
      norms coefficientStar basisStar reserve NLALocalIterationLowNumeratorInitializationProgram.arenaWords
    ring_nf
    omega

end NLALocalIterationLowNumeratorPrologGeometry
end
