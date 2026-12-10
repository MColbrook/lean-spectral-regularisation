module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorProjectionBasicWork

@[expose] public section

/-! The residual is exactly orthogonal to every prior padded column
and remains in the span of the original numerator columns. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorFactorization
open scoped BigOperators

theorem projection_zero_of_square_zero {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ)
    (x : Fin d → ℂ) (j : Fin r) (hz : columnSquare U j=0) :
    projectionCoefficients U x j=0 := by
  simp [projectionCoefficients,hz]

theorem residual_pairing {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ)
    (hOrthogonal : ∀ i j,i≠j → columnPairing U i j=0) (x : Fin d → ℂ) (k : Fin r) :
    vectorPairing (fun i=>U i k) (orthogonalResidual U x)=0 := by
  by_cases hz : columnSquare U k=0
  · have hZero:=(columnSquare_eq_zero_iff U k).mp hz
    simp [vectorPairing,hZero]
  · change vectorPairing (fun i=>U i k) (x-matApply U (projectionCoefficients U x))=0
    rw [vectorPairing_sub_right,vectorPairing_matApply U hOrthogonal]
    unfold projectionCoefficients
    have hc : (columnSquare U k : ℂ)≠0 := by exact_mod_cast hz
    field_simp
    <;> ring

theorem matApply_mem_span {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ)
    (P : Submodule ℂ (Fin d → ℂ)) (hU : ∀ j,(fun i=>U i j)∈P) (a : Fin r → ℂ) :
    matApply U a∈P := by
  have hEq : matApply U a=∑ j,a j • (fun i=>U i j) := by
    funext i
    simp [matApply,Finset.sum_apply,Pi.smul_apply,mul_comm]
  rw [hEq]
  apply Submodule.sum_mem
  intro j _
  exact P.smul_mem (a j) (hU j)

theorem residual_mem_span {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ)
    (P : Submodule ℂ (Fin d → ℂ)) (hU : ∀ j,(fun i=>U i j)∈P)
    (x : Fin d → ℂ) (hx : x∈P) : orthogonalResidual U x∈P :=
  P.sub_mem hx (matApply_mem_span U P hU (projectionCoefficients U x))

theorem residual_reconstruction {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (x : Fin d → ℂ) :
    x=matApply U (projectionCoefficients U x)+orthogonalResidual U x := by
  funext i
  simp only [Pi.add_apply,orthogonalResidual]
  ring

end NLALocalIterationLowNumeratorFactorization
end
