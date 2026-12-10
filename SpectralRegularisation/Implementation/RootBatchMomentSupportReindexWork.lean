module

public import SpectralRegularisation.Implementation.RootBatchMomentExactFeaturePackedErrorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace NLARootBatch.MomentConstruction
open scoped BigOperators
/-- Reuse Mathlib's finite image and subset sums, including empty supports. -/
theorem sum_injective_support {α β : Type*} [Fintype α] [Fintype β]
    (ι : β→α) (injective : Function.Injective ι) (f : α→ℂ)
    (zero : ∀ i,(∀ j,i≠ι j) → f i=0) :
    (∑ i,f i)=∑ j,f (ι j) := by
  classical
  have restrict : (∑ i∈Finset.univ.image ι,f i)=∑ i,f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ outside
    apply zero i
    intro j equal
    exact outside (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,equal.symm⟩)
  rw [←restrict,Finset.sum_image (fun i _ j _ equal=>injective equal)]
theorem dot_support_reindex {α β : Type*} [Fintype α] [Fintype β]
    (ι : β→α) (injective : Function.Injective ι) (u x : α→ℂ)
    (zero : ∀ i,(∀ j,i≠ι j) → u i=0) :
    (∑ i,star (u i)*x i)=∑ j,star (u (ι j))*x (ι j) := by
  apply sum_injective_support ι injective
  intro i outside;rw [zero i outside];simp
theorem product_support_reindex {α β : Type*} [Fintype α] [Fintype β]
    (ι : β→α) (injective : Function.Injective ι) (g v : α→ℂ)
    (zero : ∀ i,(∀ j,i≠ι j) → v i=0) :
    (∑ i,g i*v i)=∑ j,g (ι j)*v (ι j) := by
  apply sum_injective_support ι injective
  intro i outside;rw [zero i outside];simp

def supportedExtension {α β : Type*} (ι : β→α) (x : β→ℂ) (i : α) : ℂ := by
  classical
  exact if h:∃ j,ι j=i then x (Classical.choose h) else 0
theorem supported_extension_apply {α β : Type*}
    (ι : β→α) (injective : Function.Injective ι) (x : β→ℂ) (j : β) :
    supportedExtension ι x (ι j)=x j := by
  classical
  have present : ∃ k,ι k=ι j := ⟨j,rfl⟩
  simp only [supportedExtension,dif_pos present]
  exact congrArg x (injective (Classical.choose_spec present))

/-- The hardware needs only the rectangular supports. Its stored dot still
approximates the full intended Gram moment with the original precision. -/
theorem supported_packed_moment_error {n m w : ℕ}
    (fine : Fin m→Fin n) (coarse : Fin w→Fin n)
    (fineInjective : Function.Injective fine) (coarseInjective : Function.Injective coarse)
    (u v : Fin n→ℂ) (x : Fin m→ℂ) (G Gq : Fin n→Fin n→ℂ)
    (ε : ℝ) (ε0 : 0≤ε)
    (hu : ∀ i,‖u i‖≤2) (hv : ∀ i,‖v i‖≤2)
    (uZero : ∀ i,(∀ j,i≠fine j) → u i=0)
    (vZero : ∀ i,(∀ j,i≠coarse j) → v i=0)
    (eg : ∀ i j,‖Gq i j-G i j‖≤2*ε)
    (hardware : ∀ i,‖x i-(∑ j,Gq (fine i) (coarse j)*v (coarse j))/8‖≤ε) :
    ‖(8:ℂ)*(∑ i,star (u (fine i))*x i)-(∑ i,∑ j,star (u i)*G i j*v j)‖≤128*(n:ℝ)^2*ε := by
  classical
  let X := supportedExtension fine x
  have pointwise (i : Fin n) : u i=0 ∨ ‖X i-(∑ j,Gq i j*v j)/8‖≤ε := by
    by_cases h : u i=0
    · exact Or.inl h
    · right
      have present : ∃ j,fine j=i := by
        by_contra missing
        apply h
        apply uZero i
        intro j equal
        exact missing ⟨j,equal.symm⟩
      obtain ⟨j,rfl⟩ := present
      rw [show X (fine j)=x j from supported_extension_apply fine fineInjective x j,
        product_support_reindex coarse coarseInjective (Gq (fine j)) v vZero]
      exact hardware j
  have bound := exact_feature_packed_moment_error u v X G Gq ε ε0 hu hv eg pointwise
  have reduced : (∑ i,star (u i)*X i)=∑ i,star (u (fine i))*x i := by
    rw [dot_support_reindex fine fineInjective u X uZero]
    apply Finset.sum_congr rfl
    intro i _
    rw [show X (fine i)=x i from supported_extension_apply fine fineInjective x i]
  rwa [reduced] at bound
#print axioms sum_injective_support
#print axioms dot_support_reindex
#print axioms product_support_reindex
#print axioms supported_extension_apply
#print axioms supported_packed_moment_error
end NLARootBatch.MomentConstruction
end
