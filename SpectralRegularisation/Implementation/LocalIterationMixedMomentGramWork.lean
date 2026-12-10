module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentDataWork

@[expose] public section

/-! Exact finite Gram expansion. Arbitrary complex features and every
zero dimension remain; no geometry, orthogonality or norm oracle is used. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentContraction
open scoped BigOperators

theorem gram_quadratic_identity {k d m : ℕ} (R : Fin k → Fin d → ℂ)
    (F : Fin d → Fin m → ℂ) (c : Fin m → ℂ) :
    (quadraticForm (gramMoment R F) c).re=vectorSquare (synthesizedVector R F c) := by
  let v:=transformedFeature R F
  have hExpand : quadraticForm (gramMoment R F) c=
      ∑ a,star (synthesizedVector R F c a)*synthesizedVector R F c a := by
    calc
      quadraticForm (gramMoment R F) c=
          ∑ j,∑ l,∑ a,star (c j)*(star (v a j)*v a l)*c l := by
        simp only [quadraticForm,gramMoment,Finset.mul_sum,Finset.sum_mul]
        rfl
      _=∑ j,∑ a,∑ l,star (c j)*(star (v a j)*v a l)*c l := by
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_comm
      _=∑ a,∑ j,∑ l,star (c j)*(star (v a j)*v a l)*c l := Finset.sum_comm
      _=∑ a,star (synthesizedVector R F c a)*synthesizedVector R F c a := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [synthesizedVector,star_sum,star_mul]
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro l _
        dsimp [v]
        ring
  have hSquare : (∑ a,star (synthesizedVector R F c a)*synthesizedVector R F c a)=
      (vectorSquare (synthesizedVector R F c):ℂ) := by
    unfold vectorSquare
    push_cast
    apply Finset.sum_congr rfl
    intro a _
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply] <;> ring
  simpa only [Complex.ofReal_re] using congrArg Complex.re (hExpand.trans hSquare)

end NLALocalIterationMixedMomentContraction
end
