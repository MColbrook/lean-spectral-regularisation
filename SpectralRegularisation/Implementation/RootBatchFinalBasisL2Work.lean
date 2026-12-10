module

public import SpectralRegularisation.Implementation.RootBatchMeasuredFinalBasisWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed

/-- Coordinate accuracy of the final packed Q-product plus the separately
controlled reference basis reconstruction error gives the Euclidean accuracy
of the selected-direction proposition, with room for its prescribed sign-construction prefactor. -/
theorem final_basis_l2 {N : ℕ} (n2 : 2≤N) (actual ideal original : EuclideanSpace ℂ (Fin N))
    (compute : ∀ i,‖actual i-ideal i‖≤1/(10000*(N:ℝ)^8))
    (reference : ‖ideal-original‖≤1/(20000*(N:ℝ)^4)) :
    ‖actual-original‖≤1/(10000*(N:ℝ)^4) ∧ ‖actual-original‖<((N:ℝ)^3)⁻¹ := by
  have nr : (2:ℝ)≤N:=by exact_mod_cast n2
  have np : 0<(N:ℝ):=by linarith
  let E:=1/(10000*(N:ℝ)^8)
  have ep : 0≤E:=by dsimp [E];positivity
  have sq : ‖actual-ideal‖^2≤(N:ℝ)*E^2:=by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin N,E^2:=Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (compute i) 2)
      _ = _:=by simp
  have eu : ‖actual-ideal‖≤(N:ℝ)*E:=by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      _ ≤ _:=sq
      _ ≤ (N:ℝ)^2*E^2:=mul_le_mul_of_nonneg_right (by nlinarith only [nr,sq_nonneg ((N:ℝ)-1)]) (sq_nonneg _)
      _ = _:=by ring
  have hp : 2≤(N:ℝ)^3:=by nlinarith only [nr,pow_le_pow_right₀ (show (1:ℝ)≤N by linarith) (show 1≤3 by decide)]
  have normcap : (N:ℝ)*E≤1/(20000*(N:ℝ)^4):=by
    have eq : (N:ℝ)*E=1/(10000*(N:ℝ)^7):=by dsimp [E];field_simp <;> ring
    rw [eq];apply one_div_le_one_div_of_le (by positivity)
    calc
      20000*(N:ℝ)^4≤10000*((N:ℝ)^4*(N:ℝ)^3):=by nlinarith only [mul_le_mul_of_nonneg_left hp (pow_nonneg np.le 4)]
      _ = _:=by ring
  have tri:=dist_triangle actual ideal original;simp only [dist_eq_norm] at tri
  have exactsum : 1/(20000*(N:ℝ)^4)+1/(20000*(N:ℝ)^4)=1/(10000*(N:ℝ)^4):=by field_simp <;> ring
  have out : ‖actual-original‖≤1/(10000*(N:ℝ)^4):=by linarith only [tri,reference,eu,normcap,exactsum]
  refine ⟨out,out.trans_lt ?_⟩
  rw [←one_div];apply one_div_lt_one_div_of_lt (by positivity)
  have inc : (N:ℝ)^3≤(N:ℝ)^4:=pow_le_pow_right₀ (by linarith) (by decide)
  nlinarith only [inc,pow_pos np 4]
end NLARootBatch.Packed
end
