module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorResidualWork

@[expose] public section

/-! Exact Gram-Schmidt column replacement, reconstructed coefficients and
span preservation. Reuses Mathlib's ordinary Matrix.updateCol operation.
These are finite algebraic steps for the actual array-loop invariant. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorFactorization
open NLALocalIterationMixedMomentContraction
open scoped BigOperators

theorem matApply_updateCol_of_zero {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (j : Fin r)
    (u : Fin d → ℂ) (a : Fin r → ℂ) (D : ℂ) (hZero : ∀ i,U i j=0) :
    matApply (Matrix.updateCol U j u) (Function.update a j D)=matApply U a+D • u := by
  funext i
  have hTerm (k : Fin r) : Matrix.updateCol U j u i k*Function.update a j D k=
      U i k*a k+(if k=j then D*u i else 0) := by
    by_cases hk : k=j
    · subst k
      simp [Matrix.updateCol,hZero i]
      <;> ring
    · simp [Matrix.updateCol,hk,Function.update_of_ne hk]
  simp only [matApply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [hTerm]
  rw [Finset.sum_add_distrib]
  simp

theorem matApply_updateCol_preserves {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (j : Fin r)
    (u : Fin d → ℂ) (a : Fin r → ℂ) (ha : a j=0) :
    matApply (Matrix.updateCol U j u) a=matApply U a := by
  funext i
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k=j
  · subst k
    simp [Matrix.updateCol,ha]
  · simp [Matrix.updateCol,hk]

theorem updateCol_orthogonal {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (j : Fin r)
    (u : Fin d → ℂ) (hOrthogonal : ∀ i k,i≠k → columnPairing U i k=0)
    (hRight : ∀ k,vectorPairing (fun i=>U i k) u=0) :
    ∀ i k,i≠k → columnPairing (Matrix.updateCol U j u) i k=0 := by
  have hLeft (k : Fin r) : vectorPairing u (fun i=>U i k)=0 := by
    have h:=congrArg star (hRight k)
    rwa [vectorPairing_conj_symm,star_zero] at h
  intro i k hik
  by_cases hi : i=j
  · subst i
    have hk : k≠j:=hik.symm
    simpa [columnPairing,Matrix.updateCol,vectorPairing,hk] using hLeft k
  · by_cases hk : k=j
    · subst k
      simpa [columnPairing,Matrix.updateCol,vectorPairing,hi] using hRight i
    · simpa [columnPairing,Matrix.updateCol,hi,hk] using hOrthogonal i k hik

theorem updateCol_mem_span {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (j : Fin r)
    (u : Fin d → ℂ) (P : Submodule ℂ (Fin d → ℂ))
    (hOld : ∀ k,(fun i=>U i k)∈P) (hNew : u∈P) :
    ∀ k,(fun i=>Matrix.updateCol U j u i k)∈P := by
  intro k
  by_cases hk : k=j
  · simpa [Matrix.updateCol,hk] using hNew
  · simpa [Matrix.updateCol,hk] using hOld k

theorem updateCol_square_self {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (j : Fin r)
    (u : Fin d → ℂ) : columnSquare (Matrix.updateCol U j u) j=vectorSquare u := by
  simp [columnSquare,Matrix.updateCol,vectorSquare]

theorem updateCol_square_other {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (j k : Fin r)
    (u : Fin d → ℂ) (hkj : k≠j) :
    columnSquare (Matrix.updateCol U j u) k=columnSquare U k := by
  simp [columnSquare,Matrix.updateCol,hkj]

theorem normalizedResidual_pairing {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ)
    (hOrthogonal : ∀ i j,i≠j → columnPairing U i j=0) (x : Fin d → ℂ) (D : ℂ) (k : Fin r) :
    vectorPairing (fun i=>U i k) (fun i=>orthogonalResidual U x i/D)=0 := by
  rw [vectorPairing_div_right,residual_pairing U hOrthogonal,zero_div]

theorem normalizedResidual_mem_span {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ)
    (P : Submodule ℂ (Fin d → ℂ)) (hU : ∀ j,(fun i=>U i j)∈P)
    (x : Fin d → ℂ) (hx : x∈P) (D : ℂ) :
    (fun i=>orthogonalResidual U x i/D)∈P := by
  have h:=P.smul_mem D⁻¹ (residual_mem_span U P hU x hx)
  change (fun i=>D⁻¹*orthogonalResidual U x i)∈P at h
  simpa only [div_eq_mul_inv,mul_comm] using h

theorem normalizedResidual_reconstruct {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ)
    (j : Fin r) (hZero : ∀ i,U i j=0) (x : Fin d → ℂ) (D : ℂ) (hD : D≠0) :
    matApply (Matrix.updateCol U j (fun i=>orthogonalResidual U x i/D))
      (Function.update (projectionCoefficients U x) j D)=x := by
  rw [matApply_updateCol_of_zero U j _ _ D hZero]
  calc
    matApply U (projectionCoefficients U x)+D • (fun i=>orthogonalResidual U x i/D)=
        matApply U (projectionCoefficients U x)+orthogonalResidual U x := by
      congr 1
      funext i
      change D*(orthogonalResidual U x i/D)=orthogonalResidual U x i
      field_simp
      <;> ring
    _=x := (residual_reconstruction U x).symm

theorem zeroResidual_reconstruct {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (x : Fin d → ℂ)
    (hz : orthogonalResidual U x=0) : matApply U (projectionCoefficients U x)=x := by
  have h:=residual_reconstruction U x
  rw [hz,add_zero] at h
  exact h.symm

theorem projection_zero_of_column_zero {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ)
    (x : Fin d → ℂ) (j : Fin r) (hz : ∀ i,U i j=0) : projectionCoefficients U x j=0 :=
  projection_zero_of_square_zero U x j ((columnSquare_eq_zero_iff U j).mpr hz)

end NLALocalIterationLowNumeratorFactorization
end
