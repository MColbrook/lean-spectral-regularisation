module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGramWork

@[expose] public section

/-! Exact coefficient control of the thin factor, including complete
cancellation and rank zero. The lower column bound is explicit. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorFactorization
open NLALocalIterationMixedMomentContraction
open scoped BigOperators

theorem coefficient_square_bound {d r q : ℕ} (A : Matrix (Fin d) (Fin r) ℂ)
    (U : Matrix (Fin d) (Fin q) ℂ) (H : Matrix (Fin q) (Fin r) ℂ)
    (hFactor : A=U*H) (hOrthogonal : ∀ i j,i≠j → columnPairing U i j=0)
    (hLower : ∀ j,(1/4:ℝ) <= columnSquare U j) (c : Fin r → ℂ) :
    vectorSquare (matApply H c) <= 4*vectorSquare (matApply A c) := by
  let b:=matApply H c
  have hLowerSquare : (1/4:ℝ)*vectorSquare b <= vectorSquare (matApply U b) := by
    rw [orthogonal_square U hOrthogonal b]
    unfold vectorSquare
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have h:=mul_le_mul_of_nonneg_left (hLower j) (Complex.normSq_nonneg (b j))
    nlinarith only [h]
  have hA : matApply A c=matApply U b := by
    rw [hFactor,matApply_mul]
  rw [hA]
  exact (by dsimp [b] at hLowerSquare;linarith only [hLowerSquare])

end NLALocalIterationLowNumeratorFactorization
end
