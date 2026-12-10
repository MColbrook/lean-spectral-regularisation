module

public import SpectralRegularisation.Implementation.RootSeedGramSchmidtDiagonalWork

@[expose] public section

/-! Exact inner-product entries of a scaled Gram-Schmidt triangularization.
The original eigenvector equations imply both the zero entries below the
diagonal and the original diagonal entries; no flag or triangularity premise
is assumed. Pinned Mathlib Gram-Schmidt facts retain their original credit. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedGramSchmidt
open InnerProductSpace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

theorem scaledGram_inner_prefix (f : ι → E) (c : ι → ℂ) (i : ι) (x : E)
    (hx : x ∈ Submodule.span ℂ (scaledGram f c '' Set.Iio i)) :
    inner ℂ (scaledGram f c i) x=0 := by
  have hle : Submodule.span ℂ (scaledGram f c '' Set.Iio i) ≤
      LinearMap.ker (innerSL ℂ (scaledGram f c i)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change inner ℂ (scaledGram f c i) (scaledGram f c j)=0
    exact scaledGram_orthogonal f c i j (ne_of_gt hj)
  exact hle hx

theorem scaledGram_inner_action_below (F : Module.End ℂ E) (f : ι → E)
    (nodes : ι → ℂ) (he : ∀ i, F (f i)=nodes i • f i)
    (c : ι → ℂ) (hc : ∀ i, c i≠0) (i j : ι) (hji : j < i) :
    inner ℂ (scaledGram f c i) (F (scaledGram f c j))=0 := by
  apply scaledGram_inner_prefix f c i
  apply (Submodule.span_mono (Set.image_mono (show Set.Iic j ⊆ Set.Iio i from
    fun _ hk => lt_of_le_of_lt hk hji)))
  exact scaledGram_flag_invariant F f nodes he c hc j

theorem scaledGram_inner_action_diagonal (F : Module.End ℂ E) (f : ι → E)
    (nodes : ι → ℂ) (he : ∀ i, F (f i)=nodes i • f i)
    (c : ι → ℂ) (hc : ∀ i, c i≠0) (i : ι) :
    inner ℂ (scaledGram f c i) (F (scaledGram f c i))=
      nodes i*((‖scaledGram f c i‖^2 : ℝ):ℂ) := by
  have hz := scaledGram_eigenvalue_mod_scaledPrefix F f nodes he c hc i
  have hh := scaledGram_inner_prefix f c i _ hz
  have hself : inner ℂ (scaledGram f c i) (scaledGram f c i)=
      ((‖scaledGram f c i‖^2 : ℝ):ℂ) := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [inner_sub_right,inner_smul_right,hself] at hh
  exact sub_eq_zero.mp hh

end NLARootSeedGramSchmidt
end
