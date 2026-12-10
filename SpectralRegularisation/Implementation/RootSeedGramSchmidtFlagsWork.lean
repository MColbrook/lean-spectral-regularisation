module

public import SpectralRegularisation.Implementation.RootSeedGramSchmidtReuseWork

@[expose] public section

/-! Nonzero column scaling preserves the ordered Gram-Schmidt flags.
The invariant-subspace proof uses only the given eigenvector equations;
no triangularization or invariant-flag premise is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedGramSchmidt
open scoped BigOperators
open InnerProductSpace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

theorem scaledGram_span_image (f : ι → E) (c : ι → ℂ)
    (hc : ∀ j, c j≠0) (S : Set ι) :
    Submodule.span ℂ (scaledGram f c '' S)=
      Submodule.span ℂ (gramSchmidt ℂ f '' S) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i,hi,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have heq : gramSchmidt ℂ f i=(c i)⁻¹ • scaledGram f c i := by
      simp [scaledGram,smul_smul,hc i]
    rw [heq]
    exact Submodule.smul_mem _ (c i)⁻¹ (Submodule.subset_span ⟨i,hi,rfl⟩)

theorem scaledGram_span_Iic (f : ι → E) (c : ι → ℂ)
    (hc : ∀ j, c j≠0) (j : ι) :
    Submodule.span ℂ (scaledGram f c '' Set.Iic j)=
      Submodule.span ℂ (f '' Set.Iic j) := by
  rw [scaledGram_span_image f c hc,span_gramSchmidt_Iic]

theorem scaledGram_span_Iio (f : ι → E) (c : ι → ℂ)
    (hc : ∀ j, c j≠0) (j : ι) :
    Submodule.span ℂ (scaledGram f c '' Set.Iio j)=
      Submodule.span ℂ (f '' Set.Iio j) := by
  rw [scaledGram_span_image f c hc,span_gramSchmidt_Iio]

theorem eigenvectors_span_invariant (F : Module.End ℂ E) (f : ι → E)
    (nodes : ι → ℂ) (he : ∀ i, F (f i)=nodes i • f i) (S : Set ι) :
    ∀ x ∈ Submodule.span ℂ (f '' S), F x ∈ Submodule.span ℂ (f '' S) := by
  let P := Submodule.span ℂ (f '' S)
  have hstable : P ≤ P.comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change F (f i) ∈ P
    rw [he i]
    exact Submodule.smul_mem P (nodes i) (Submodule.subset_span ⟨i,hi,rfl⟩)
  intro x hx
  exact hstable hx

theorem scaledGram_flag_invariant (F : Module.End ℂ E) (f : ι → E)
    (nodes : ι → ℂ) (he : ∀ i, F (f i)=nodes i • f i)
    (c : ι → ℂ) (hc : ∀ i, c i≠0) (j : ι) :
    F (scaledGram f c j) ∈ Submodule.span ℂ (scaledGram f c '' Set.Iic j) := by
  rw [scaledGram_span_Iic f c hc]
  apply eigenvectors_span_invariant F f nodes he (Set.Iic j)
  rw [←scaledGram_span_Iic f c hc]
  exact Submodule.subset_span ⟨j,le_rfl,rfl⟩

end NLARootSeedGramSchmidt
end
