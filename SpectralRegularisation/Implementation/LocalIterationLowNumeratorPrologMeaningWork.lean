module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPrologArgumentsWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorColumnUpdateWork

@[expose] public section

/-! Finite meanings of the actual projection, reconstruction and squared
sum calls. The value_complex identity is an attributed replay of the
checked CandidateStatisticsWordFrames.value_complex argument, with no
new numerical trust or repeated mathematical credit. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorPrologMeaning
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationLowNumeratorFactorization NLALocalIterationMixedMomentContraction
open scoped BigOperators

def basisArray (d r S : ℕ) (memory : ℕ → ℝ) : Matrix (Fin d) (Fin r) ℂ :=
  fun i k=>star (readComplex memory S (k.val*d+i.val))

def sourceColumn (d r A j : ℕ) (memory : ℕ → ℝ) : Fin d → ℂ :=
  fun i=>readComplex memory A (i.val*r+j)

theorem dot_value {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (x : Fin d → ℂ)
    (S X : ℕ) (memory : ℕ → ℝ)
    (hU : ∀ k : Fin r,∀ i : Fin d,readComplex memory S (k.val*d+i.val)=star (U i k))
    (hX : ∀ i : Fin d,readComplex memory X i.val=x i) (k : Fin r) :
    NLAGeneralRectangularProductWords.entryValue memory 1 d S X k.val 0=
      vectorPairing (fun i=>U i k) x := by
  unfold NLAGeneralRectangularProductWords.entryValue
  simp only [Nat.mul_one,Nat.add_zero]
  rw [←Fin.sum_univ_eq_sum_range (fun i : ℕ=>readComplex memory S (k.val*d+i)*readComplex memory X i)]
  unfold vectorPairing
  apply Finset.sum_congr rfl
  intro i _
  rw [hU k i,hX i]

theorem sum_value {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (a : Fin r → ℂ)
    (S P : ℕ) (memory : ℕ → ℝ)
    (hU : ∀ i : Fin d,∀ k : Fin r,readComplex memory S (i.val*r+k.val)=U i k)
    (hP : ∀ k : Fin r,readComplex memory P k.val=a k) (i : Fin d) :
    NLAGeneralRectangularProductWords.entryValue memory 1 r S P i.val 0=matApply U a i := by
  unfold NLAGeneralRectangularProductWords.entryValue
  simp only [Nat.mul_one,Nat.add_zero]
  rw [←Fin.sum_univ_eq_sum_range (fun k : ℕ=>readComplex memory S (i.val*r+k)*readComplex memory P k)]
  unfold matApply
  apply Finset.sum_congr rfl
  intro k _
  rw [hU i k,hP k]

theorem value_complex (d source : ℕ) (memory : ℕ → ℝ) :
    NLAVectorSquaredSumProgram.value d 1 source memory=
      vectorSquare (fun i : Fin d=>readComplex memory source i.val) := by
  unfold vectorSquare
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>Complex.normSq (readComplex memory source i))]
  simp [NLAVectorSquaredSumProgram.value,Complex.normSq_apply,readComplex,pow_two]

theorem scale_projection {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (x : Fin d → ℂ)
    (before after : ℕ → ℝ) (norms P : ℕ)
    (hDot : ∀ k : Fin r,readComplex before P k.val=vectorPairing (fun i=>U i k) x)
    (hNorm : ∀ k : Fin r,before (norms+k.val)=columnSquare U k)
    (hScale : ∀ k : Fin r,readComplex after P k.val=
      readComplex before P k.val/(before (norms+k.val):ℂ)) :
    ∀ k : Fin r,readComplex after P k.val=projectionCoefficients U x k := by
  intro k
  rw [hScale k,hDot k,hNorm k]
  rfl

theorem subtract_residual {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (x : Fin d → ℂ)
    (before after : ℕ → ℝ) (X S R : ℕ)
    (hX : ∀ i : Fin d,readComplex before X i.val=x i)
    (hS : ∀ i : Fin d,readComplex before S i.val=matApply U (projectionCoefficients U x) i)
    (hSub : ∀ z,z < 2*d → after (R+z)=before (X+z)-before (S+z)) :
    ∀ i : Fin d,readComplex after R i.val=orthogonalResidual U x i := by
  intro i
  have hw : readComplex after R i.val=readComplex before X i.val-readComplex before S i.val := by
    apply Complex.ext
    · simpa only [readComplex,Complex.sub_re] using hSub (2*i.val) (by omega)
    · simpa only [readComplex,Complex.sub_im,Nat.add_assoc] using hSub (2*i.val+1) (by omega)
  rw [hw,hX i,hS i]
  rfl

end NLALocalIterationLowNumeratorPrologMeaning
end
