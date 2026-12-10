module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialParametersWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialProxyWork

@[expose] public section

/-! Ordinary row/vector conjugation and rank-one Frobenius caps. The small-n
terminal policy is the literal original manuscript branch. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLocalStagePotential
open DeterministicSpectralRegularisation Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator

theorem euclidean_star_norm {n : ℕ} (v : Fin n → ℂ) :
    ‖(toLp 2 (fun i=>star (v i)) : EuclideanSpace ℂ (Fin n))‖=
      ‖(toLp 2 v : EuclideanSpace ℂ (Fin n))‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq,norm_star]

theorem outer_frobenius_cap {n : ℕ} (u v : Fin n → ℂ)
    (hu : ‖(toLp 2 u : EuclideanSpace ℂ (Fin n))‖≤1)
    (hv : ‖(toLp 2 v : EuclideanSpace ℂ (Fin n))‖≤1) :
    frobeniusSquared (outerProduct u v)≤1 := by
  have hOuter : frob (outerProduct u v)≤1 := by
    rw [frob_outer]
    simpa using mul_le_mul hu hv (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
  have hs : (frob (outerProduct u v))^2=frobeniusSquared (outerProduct u v) :=
    Real.sq_sqrt (frobeniusSquared_nonneg _)
  nlinarith [frob_nonneg (outerProduct u v)]

theorem paperM_nonaccelerated (p : Parameters) (h : ¬accelerated p) : paperM p.n p.depth=1 := by
  by_cases hSmall : p.n<2^20
  · simp only [paperM,if_pos hSmall]
    exact NLARootPhaseParameters.phaseM_terminal p.n 2 (by decide)
  · have hDepth : 2≤p.depth := by
      by_contra hd
      apply h
      exact ⟨by omega,by omega⟩
    simp only [paperM,if_neg hSmall]
    exact NLARootPhaseParameters.phaseM_terminal p.n p.depth hDepth

end NLARootLocalStagePotential
end
