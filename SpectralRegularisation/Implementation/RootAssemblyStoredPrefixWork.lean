module


public import SpectralRegularisation.Implementation.RootAssemblySelectedChildWork
public import SpectralRegularisation.Implementation.RootSeedTriangularRootWork

@[expose] public section


noncomputable section
namespace NLARootAssemblyAdaptedBasis

open DeterministicSpectralRegularisation Matrix NLARootSeedPhysicalGramVector
open NLARootSeedPhysicalGramRoot NLARootSeedGramSchmidt NLARootSeedGramMatrices
open NLARootSeedPhysicalGramTriangular
open scoped Matrix.Norms.L2Operator BigOperators

/-- The argument of physical_prefix depends only on the actual basis certificate.
This version reads the columns preserved by all three physical matrix writes.
The suffix columns can be independent coordinate vectors used for completion,
so the eigenvector equation is required only for the retained input prefix.
The explicit inverse is the stored conjugate transpose scaled by inverse
squared column lengths. -/
theorem prefix_of_basis {n p source output : ℕ} (hp : p < n)
    (initial final : MachineState) (h : NLARootSeedTriangularViews.Basis n output (matrixColumn n source initial.memory) final.memory)
    (B : CMatrix n) (values : Fin n → ℂ)
    (he : ∀ j : Fin n, j.val < p → Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) B
      (matrixColumn n source initial.memory j) = values j • matrixColumn n source initial.memory j) :
    let f := matrixColumn n source initial.memory
    let u := outputColumn n output final.memory
    let S := storedMatrix n output final.memory
    let J := dual u
    J*S=1 ∧ S*J=1 ∧ ‖S‖≤1 ∧ ‖J‖≤128/127 ∧ ‖S‖*‖J‖≤1.02 ∧
    (∀ i j : Fin n, p ≤ i.val → j.val < p → (J*B*S) i j = 0) ∧
    (∀ i j : Fin n, p ≤ i.val → j.val < p → (J*columns f) i j = 0) ∧
    (∀ j : Fin n, j.val < p →
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) B (u j) ∈
        Submodule.span ℂ (u '' Set.Iio (⟨p,hp⟩ : Fin n))) := by
  intro f u S J
  let cut : Fin n := ⟨p,hp⟩
  let V := Submodule.span ℂ (f '' Set.Iio cut)
  let T := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) B).toLinearMap
  obtain ⟨c,hc,hu⟩ := h.basis
  have hu' : u = scaledGram f c := funext hu
  have hspan : Submodule.span ℂ (u '' Set.Iio cut) = V := by
    rw [hu']; exact scaledGram_span_Iio f c hc cut
  have horth : Pairwise (fun i j => inner ℂ (u i) (u j)=0) := by
    rw [hu']; exact fun i j hij => scaledGram_orthogonal f c i j hij
  have hpos : ∀ j, 0 < ‖u j‖ ^ 2 := fun j => lt_of_lt_of_le (by norm_num : (0:ℝ)<127/128) (h.squared_window j).1
  have hS : columns u = S := columns_eq_storedMatrix n output final.memory
  have hi : V ≤ V.comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) B (f j) ∈ V
    rw [he j hj]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)
  have mem (j : Fin n) (hj : j.val < p) : T (u j) ∈ Submodule.span ℂ (u '' Set.Iio cut) := by
    rw [hspan]
    apply hi
    rw [← hspan]
    exact Submodule.subset_span ⟨j,hj,rfl⟩
  have orth (i : Fin n) (hii : p ≤ i.val) (x : EuclideanSpace ℂ (Fin n))
      (hx : x ∈ Submodule.span ℂ (u '' Set.Iio cut)) : inner ℂ (u i) x = 0 := by
    have hle : Set.Iio cut ⊆ Set.Iio i := fun j hj => lt_of_lt_of_le hj hii
    have hx' := Submodule.span_mono (Set.image_mono hle) hx
    rw [hu'] at hx' ⊢
    exact scaledGram_inner_prefix f c i x hx'
  refine ⟨?_,?_,?_,?_,?_,?_,?_,mem⟩
  · rw [←hS]; exact dual_mul_columns u horth hpos
  · rw [←hS]; exact columns_mul_dual u horth hpos
  · rw [←hS]; exact columns_norm_le_one u horth (fun j => (h.squared_window j).2)
  · exact dual_norm_cap u horth h.squared_window
  · rw [←hS]; exact (basis_condition_cap u horth h.squared_window).trans (by norm_num)
  · intro i j hii hj
    rw [← hS]
    change conjugated B u i j = 0
    have hz : inner ℂ (u i) (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) B (u j)) = 0 := orth i hii _ (mem j hj)
    rw [conjugated_entry,hz,mul_zero]
  · intro i j hii hj
    have hx : f j ∈ Submodule.span ℂ (u '' Set.Iio cut) := by
      rw [hspan]; exact Submodule.subset_span ⟨j,hj,rfl⟩
    change (dual u * columns f) i j = 0
    unfold dual
    rw [Matrix.mul_assoc]
    unfold NLARootSeedGramCondition.inverseGramMatrix
    rw [Matrix.diagonal_mul,cross_gram_entry,orth i hii _ hx,mul_zero]

end NLARootAssemblyAdaptedBasis

end
