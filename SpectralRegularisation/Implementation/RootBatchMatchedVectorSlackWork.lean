module

public import SpectralRegularisation.Implementation.RootBatchCompactCofactorSelectionWork

@[expose] public section

/-! Reserve the relative error budget needed to normalize reconstructed
columns and rows after moving from a matched node to the true root.
The argument uses the original absolute source accuracy and the lower
norm of the actual selected cofactors. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open Matrix NLAResolventVectorAlgebra NLAResolventVectorAccuracy NLAResolventTrueVectors
open scoped Matrix.Norms.L2Operator

theorem selected_relative_slack {n : ℕ} (H lo err : ℝ) (hn : 1≤n) (size : 100≤H) (dim : (n:ℝ)≤H)
    (floorBound : H⁻¹^(8*n)≤lo) (cap : err≤H⁻¹^(52*n)) :
    err≤(1/(10000*(n:ℝ)^2))*lo := by
  have hp : 0<H:=by linarith
  have np : 0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have quota : 10000*(n:ℝ)^2≤H^(44*n):=by
    calc
      _ ≤ H^2*H^2:=mul_le_mul (by nlinarith only [size,sq_nonneg (H-100)]) (by gcongr) (by positivity) (by positivity)
      _ = H^4:=by ring
      _ ≤ _:=pow_le_pow_right₀ (by linarith) (by omega)
  have tail : H⁻¹^(44*n)≤1/(10000*(n:ℝ)^2):=by
    rw [inv_pow,one_div];exact (inv_le_inv₀ (by positivity) (by positivity)).2 quota
  calc
    err ≤ H⁻¹^(52*n):=cap
    _ = H⁻¹^(44*n)*H⁻¹^(8*n):=by rw [←pow_add];congr 1;omega
    _ ≤ _:=mul_le_mul tail floorBound (by positivity) (by positivity)

theorem matched_vector_slack {n r s : ℕ} (D : SourceData n r s) (i : Fin n) (z : ℂ)
    (close : ‖z-D.μ i‖≤D.H⁻¹^(60*n)) (a b : Fin r) (c d : Fin s)
    (right : ∀ k l,‖(rightSmall D.eigenvals z D.Q D.F D.S).adjugate k l‖≤‖(rightSmall D.eigenvals z D.Q D.F D.S).adjugate a b‖)
    (left : ∀ k l,‖(leftSmall D.eigenvals z D.Q D.F D.S).adjugate k l‖≤‖(leftSmall D.eigenvals z D.Q D.F D.S).adjugate c d‖) :
    ‖sourceRight D z b-sourceRight D (D.μ i) b‖≤(1/(10000*(n:ℝ)^2))*‖sourceRight D (D.μ i) b‖ ∧
    ‖sourceLeft D z c-sourceLeft D (D.μ i) c‖≤(1/(10000*(n:ℝ)^2))*‖sourceLeft D (D.μ i) c‖ := by
  have hn : 1≤n:=by have := D.dimension;omega
  have dist:=source_absolute_vector_pairing_errors D i z b c close
  have good:=selected_true_vector_norm_lower D i z close a b c d right left
  have nr : (1:ℝ)≤n:=by exact_mod_cast hn
  have dim : (n:ℝ)≤D.H:=(by simpa using pow_le_pow_right₀ nr (show 1≤(4:ℕ) by decide) : (n:ℝ)≤(n:ℝ)^4) |>.trans D.dimension_H
  exact ⟨selected_relative_slack _ _ _ hn D.H_large dim good.1 dist.1,
    selected_relative_slack _ _ _ hn D.H_large dim good.2 dist.2.1⟩

end NLARootBatch
end
