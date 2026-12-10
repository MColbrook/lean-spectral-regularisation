module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorDataWork

@[expose] public section

/-! Exact finite orthogonal-column square identity. This specializes the
checked mixed-moment Gram identity; no numerical norm or rank is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorFactorization
open NLALocalIterationMixedMomentContraction
open scoped BigOperators

theorem star_self_normSq (z : ℂ) : star z*z=(Complex.normSq z : ℂ) := by
  apply Complex.ext <;> simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

theorem columnPairing_self {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℂ) (j : Fin q) :
    columnPairing U j j=(columnSquare U j : ℂ) := by
  unfold columnPairing columnSquare
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  exact star_self_normSq _

theorem matApply_mul {d q r : ℕ} (U : Matrix (Fin d) (Fin q) ℂ)
    (H : Matrix (Fin q) (Fin r) ℂ) (c : Fin r → ℂ) :
    matApply (U*H) c=matApply U (matApply H c) := by
  funext i
  simp only [matApply,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem orthogonal_square {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℂ)
    (hOrthogonal : ∀ i j,i≠j → columnPairing U i j=0) (b : Fin q → ℂ) :
    vectorSquare (matApply U b)=∑ j,Complex.normSq (b j)*columnSquare U j := by
  let I : Matrix (Fin d) (Fin d) ℂ:=1
  have hFeature : transformedFeature I U=U := by
    funext i j
    simp [transformedFeature,I,Matrix.one_apply]
  have hGram : gramMoment I U=columnPairing U := by
    funext j l
    simp only [gramMoment,hFeature,columnPairing]
  have hVector : synthesizedVector I U b=matApply U b := by
    funext i
    simp only [synthesizedVector,hFeature,matApply]
  have hForm : quadraticForm (columnPairing U) b=
      ∑ j,star (b j)*(columnSquare U j : ℂ)*b j := by
    unfold quadraticForm
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single j]
    · rw [columnPairing_self]
    · intro l _ hlj
      rw [hOrthogonal j l hlj.symm,mul_zero,zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ j))
  have hReal : (∑ j,star (b j)*(columnSquare U j : ℂ)*b j)=
      ((∑ j,Complex.normSq (b j)*columnSquare U j : ℝ):ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    calc
      star (b j)*(columnSquare U j : ℂ)*b j=
          (star (b j)*b j)*(columnSquare U j : ℂ) := by ring
      _=(Complex.normSq (b j):ℂ)*(columnSquare U j : ℂ) := by rw [star_self_normSq]
  have h:=gram_quadratic_identity I U b
  rw [hGram,hVector,hForm,hReal,Complex.ofReal_re] at h
  exact h.symm

end NLALocalIterationLowNumeratorFactorization
end
