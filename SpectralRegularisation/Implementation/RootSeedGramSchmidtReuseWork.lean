module

public import SpectralRegularisation
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

@[expose] public section

/-! Exact Gram-Schmidt facts reused from Mathlib, originally developed by
Jiale Miao, Kevin Buzzard and Alexander Bentkamp (Apache 2.0).
The pinned GramSchmidtOrtho source/object closure is separately hash-guarded.
These statements are algebra, not a RAM implementation. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedGramSchmidt
open scoped BigOperators
open InnerProductSpace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

def scaledGram (f : ι → E) (c : ι → ℂ) (j : ι) : E :=
  c j • gramSchmidt ℂ f j

theorem scaledGram_ne_zero (f : ι → E) (c : ι → ℂ)
    (hf : LinearIndependent ℂ f) (hc : ∀ j, c j≠0) (j : ι) :
    scaledGram f c j≠0 := by
  exact smul_ne_zero (hc j) (gramSchmidt_ne_zero j hf)

theorem scaledGram_orthogonal (f : ι → E) (c : ι → ℂ)
    (i j : ι) (hij : i≠j) :
    inner ℂ (scaledGram f c i) (scaledGram f c j)=0 := by
  simp [scaledGram,inner_smul_left,inner_smul_right,gramSchmidt_orthogonal ℂ f hij]

theorem scaledGram_span_singleton (f : ι → E) (c : ι → ℂ)
    (j : ι) (hc : c j≠0) :
    ℂ ∙ scaledGram f c j=ℂ ∙ gramSchmidt ℂ f j := by
  exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc) _

theorem scaledGram_projection (f : ι → E) (c : ι → ℂ)
    (i j : ι) (hc : c i≠0) :
    (ℂ ∙ scaledGram f c i).starProjection (f j)
      =(ℂ ∙ gramSchmidt ℂ f i).starProjection (f j) := by
  simp only [scaledGram_span_singleton f c i hc]

theorem scaledGram_projection_formula (f : ι → E) (c : ι → ℂ) (i j : ι) :
    (ℂ ∙ scaledGram f c i).starProjection (f j)=
      (inner ℂ (scaledGram f c i) (f j) /
        ((‖scaledGram f c i‖^2 : ℝ):ℂ)) • scaledGram f c i :=
  starProjection_singleton ℂ (f j)

theorem gramSchmidt_residual_of_scaled (f : ι → E) (c : ι → ℂ)
    (hc : ∀ j, c j≠0) (j : ι) :
    gramSchmidt ℂ f j=f j-
      ∑ i ∈ Finset.Iio j,
        (inner ℂ (scaledGram f c i) (f j) /
          ((‖scaledGram f c i‖^2 : ℝ):ℂ)) • scaledGram f c i := by
  rw [gramSchmidt_def]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [←scaledGram_projection f c i j (hc i),scaledGram_projection_formula]

theorem scaledGram_norm_square_positive (f : ι → E) (c : ι → ℂ)
    (hf : LinearIndependent ℂ f) (hc : ∀ j, c j≠0) (j : ι) :
    0 < ‖scaledGram f c j‖^2 :=
  sq_pos_of_pos (norm_pos_iff.mpr (scaledGram_ne_zero f c hf hc j))

end NLARootSeedGramSchmidt
end
