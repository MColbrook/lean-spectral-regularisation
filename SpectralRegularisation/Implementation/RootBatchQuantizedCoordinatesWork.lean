module

public import SpectralRegularisation.Implementation.RootBatchWeightedReferenceErrorsWork

@[expose] public section

/-! Single row of either quantized sign transform. The actual shared
signs have modulus at most one. Each complex rounding error is bounded
by the two component mesh errors. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation

theorem complex_mesh (x y : ℂ) (e : ℝ) (hre : |x.re-y.re|≤e) (him : |x.im-y.im|≤e) : ‖x-y‖≤2*e := by
  have bound:=Complex.norm_le_abs_re_add_abs_im (x-y)
  simp only [Complex.sub_re,Complex.sub_im] at bound
  linarith

theorem signed_mesh_sum {n : ℕ} (a b σ : Fin n→ℂ) (e : ℝ) (herr : ∀ i,‖a i-b i‖≤2*e)
    (signs : ∀ i,‖σ i‖≤1) :
    ‖(∑ j,a j*σ j)-(∑ j,b j*σ j)‖≤2*n*e := by
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j,‖a j*σ j-b j*σ j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n,2*e := by
      apply Finset.sum_le_sum
      intro i _
      rw [←sub_mul,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (signs i)).trans (herr i)
    _ = _ := by simp;ring

theorem quantized_coordinates {n : ℕ} (X W Xhat What : CMatrix n) (u v : Fin n→ℂ)
    (k : Fin n→ℕ) (e : ℝ) (us : ∀ i,‖u i‖≤1) (vs : ∀ i,‖v i‖≤1)
    (wre : ∀ i j,|(What i j).re-(W i j).re|≤e) (wim : ∀ i j,|(What i j).im-(W i j).im|≤e)
    (xre : ∀ i j,|(Xhat j i).re-(X j i).re|≤e/(2:ℝ)^(k i))
    (xim : ∀ i j,|(Xhat j i).im-(X j i).im|≤e/(2:ℝ)^(k i)) :
    (∀ i,‖(What *ᵥ u) i-(W *ᵥ u) i‖≤2*n*e) ∧
    (∀ i,‖((fun j=>star (v j)) ᵥ* Xhat) i-((fun j=>star (v j)) ᵥ* X) i‖≤2*n*e/(2:ℝ)^(k i)) := by
  constructor
  · intro i
    exact signed_mesh_sum _ _ u e (fun j=>complex_mesh _ _ _ (wre i j) (wim i j)) us
  · intro i
    have h:=signed_mesh_sum (fun j=>Xhat j i) (fun j=>X j i) (fun j=>star (v j)) (e/(2:ℝ)^(k i))
      (fun j=>complex_mesh _ _ _ (xre i j) (xim i j)) (fun j=>by simpa only [norm_star] using vs j)
    calc
      _ = ‖(∑ j,Xhat j i*star (v j))-(∑ j,X j i*star (v j))‖ := by simp [Matrix.vecMul,dotProduct,mul_comm]
      _ ≤ _ := h
      _ = _ := by ring

end NLARootBatch.Gather
end
