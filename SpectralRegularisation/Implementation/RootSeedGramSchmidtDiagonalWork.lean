module

public import SpectralRegularisation.Implementation.RootSeedGramSchmidtFlagsWork

@[expose] public section

/-! Exact diagonal action on successive Gram-Schmidt quotients.
These finite-dimensional seed identities retain the original eigenvalue at
each position after any nonzero scaling of the orthogonalized columns.
There is no machine execution or approximate flag assumption. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedGramSchmidt
open scoped BigOperators
open InnerProductSpace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

theorem gramSchmidt_difference_mem (f : ι → E) (j : ι) :
    gramSchmidt ℂ f j-f j ∈ Submodule.span ℂ (f '' Set.Iio j) := by
  let P := Submodule.span ℂ (f '' Set.Iio j)
  let z : E := ∑ i ∈ Finset.Iio j,
    (inner ℂ (gramSchmidt ℂ f i) (f j) / (‖gramSchmidt ℂ f i‖ : ℂ)^2) •
      gramSchmidt ℂ f i
  have hz : z ∈ P := by
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.smul_mem
    change gramSchmidt ℂ f i ∈ Submodule.span ℂ (f '' Set.Iio j)
    rw [←span_gramSchmidt_Iio ℂ f j]
    exact Submodule.subset_span ⟨i,Finset.mem_Iio.mp hi,rfl⟩
  have hcomp : f j=gramSchmidt ℂ f j+z := gramSchmidt_def'' ℂ f j
  have heq : gramSchmidt ℂ f j-f j= -z := by
    calc
      _ = gramSchmidt ℂ f j-(gramSchmidt ℂ f j+z) :=
        congrArg (fun x : E => gramSchmidt ℂ f j-x) hcomp
      _ = -z := by abel
  rw [heq]
  exact Submodule.neg_mem P hz

theorem scaledGram_difference_mem (f : ι → E) (c : ι → ℂ) (j : ι) :
    scaledGram f c j-c j • f j ∈ Submodule.span ℂ (f '' Set.Iio j) := by
  rw [scaledGram,←smul_sub]
  exact Submodule.smul_mem _ (c j) (gramSchmidt_difference_mem f j)

theorem scaledGram_eigenvalue_mod_originalPrefix (F : Module.End ℂ E)
    (f : ι → E) (nodes : ι → ℂ) (he : ∀ i, F (f i)=nodes i • f i)
    (c : ι → ℂ) (j : ι) :
    F (scaledGram f c j)-nodes j • scaledGram f c j
      ∈ Submodule.span ℂ (f '' Set.Iio j) := by
  let r := scaledGram f c j-c j • f j
  have hr : r ∈ Submodule.span ℂ (f '' Set.Iio j) := scaledGram_difference_mem f c j
  have hFr := eigenvectors_span_invariant F f nodes he (Set.Iio j) r hr
  have hid : F (scaledGram f c j)-nodes j • scaledGram f c j=
      F r-nodes j • r := by
    dsimp [r]
    rw [map_sub,map_smul,he j]
    module
  rw [hid]
  exact Submodule.sub_mem _ hFr (Submodule.smul_mem _ (nodes j) hr)

theorem scaledGram_eigenvalue_mod_scaledPrefix (F : Module.End ℂ E)
    (f : ι → E) (nodes : ι → ℂ) (he : ∀ i, F (f i)=nodes i • f i)
    (c : ι → ℂ) (hc : ∀ i, c i≠0) (j : ι) :
    F (scaledGram f c j)-nodes j • scaledGram f c j
      ∈ Submodule.span ℂ (scaledGram f c '' Set.Iio j) := by
  rw [scaledGram_span_Iio f c hc]
  exact scaledGram_eigenvalue_mod_originalPrefix F f nodes he c j

end NLARootSeedGramSchmidt
end
