module

public import SpectralRegularisation.Implementation.RootBatchPenaltyHistoryWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalRealGroupQueryWork

@[expose] public section

/-! Entrywise mesh bounds for the explicit matrix in the phase
coefficient. The unit-size sign entries and the paper's dyadic precision
already imply the required absolute error, including for the conjugated
imaginary part of the trace. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Proxy
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootBatch.Log

theorem entry_trace_error {n : ℕ} (E A : CMatrix n) (u v : Fin n→ℝ) (e : ℝ)
    (hu : ∀ i,|u i|≤1) (hv : ∀ j,|v j|≤1)
    (real : ∀ i j,|(A i j).re-(E i j).re|≤e) (imag : ∀ i j,|(A i j).im-(E i j).im|≤e) :
    ‖Matrix.trace (Aᴴ*realDirection u v)-Matrix.trace (Eᴴ*realDirection u v)‖≤n^2*(2*e) := by
  have one (i j : Fin n) : ‖star (A i j)*realDirection u v i j-star (E i j)*realDirection u v i j‖≤2*e:=by
    rw [←sub_mul,←star_sub,norm_mul,norm_star]
    have δ : ‖A i j-E i j‖≤2*e:=by
      have h:=Complex.norm_le_abs_re_add_abs_im (A i j-E i j)
      simp only [Complex.sub_re,Complex.sub_im] at h
      linarith [real i j,imag i j]
    have ω : ‖realDirection u v i j‖≤1:=by
      change ‖(u i:ℂ)*(v j:ℂ)‖≤1
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      simpa only [one_mul] using mul_le_mul (hu i) (hv j) (abs_nonneg _) zero_le_one
    exact (mul_le_of_le_one_right (norm_nonneg _) ω).trans δ
  rw [trace_cross,trace_cross,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin n,‖(∑ j,star (A i j)*realDirection u v i j)-∑ j,star (E i j)*realDirection u v i j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin n,∑ _ : Fin n,(2*e) := by
      apply Finset.sum_le_sum;intro i hi
      rw [←Finset.sum_sub_distrib]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>one i j))
    _ = _ := by simp;ring

theorem phase_mesh_error (p : Parameters) (E A : CMatrix p.n) (u v : Fin p.n→ℝ) (e : ℝ)
    (hu : ∀ i,|u i|≤1) (hv : ∀ j,|v j|≤1)
    (real : ∀ i j,|(A i j).re-(E i j).re|≤e) (imag : ∀ i j,|(A i j).im-(E i j).im|≤e)
    (precision : e≤p.delta/((2:ℝ)^40*(p.n:ℝ)^4*(1+(p.L:ℝ))^2))
    (budget : |2*nu p*p.radius| *p.delta≤(2:ℝ)^10*(p.n:ℝ)^2*(1+(p.L:ℝ))) :
    ‖coefficient p A (realDirection u v)-coefficient p E (realDirection u v)‖≤1/100 := by
  have nn : (0:ℝ)<p.n:=by exact_mod_cast (show 0<p.n by have:=p.order;omega)
  have lev : 0<(1+(p.L:ℝ)):=by positivity
  have den : 0<(2:ℝ)^40*(p.n:ℝ)^4*(1+(p.L:ℝ))^2:=by positivity
  have imp:=entry_trace_error E A u v e hu hv real imag
  rw [coefficient,coefficient,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |2*nu p*p.radius| *((p.n:ℝ)^2*(2*e)) := mul_le_mul_of_nonneg_left imp (abs_nonneg _)
    _ ≤ |2*nu p*p.radius| *((p.n:ℝ)^2*(2*(p.delta/((2:ℝ)^40*(p.n:ℝ)^4*(1+(p.L:ℝ))^2)))) := by gcongr
    _ = (|2*nu p*p.radius| *p.delta)*((p.n:ℝ)^2*2)/((2:ℝ)^40*(p.n:ℝ)^4*(1+(p.L:ℝ))^2) := by ring
    _ ≤ ((2:ℝ)^10*(p.n:ℝ)^2*(1+(p.L:ℝ)))*((p.n:ℝ)^2*2)/((2:ℝ)^40*(p.n:ℝ)^4*(1+(p.L:ℝ))^2) := by gcongr
    _ ≤ _ := by
      apply (div_le_iff₀ den).2
      have grow : 1+(p.L:ℝ)≤(1+(p.L:ℝ))^2:=by nlinarith only [Nat.cast_nonneg (α:=ℝ) p.L,sq_nonneg (p.L:ℝ)]
      have scaled:=mul_le_mul_of_nonneg_left grow (show 0≤(p.n:ℝ)^4 by positivity)
      nlinarith only [scaled,mul_nonneg (show 0≤(p.n:ℝ)^4 by positivity) (sq_nonneg (1+(p.L:ℝ)))]

end NLARootBatch.Proxy
end
