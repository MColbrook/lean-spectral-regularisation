module

public import SpectralRegularisation.Implementation.RootBatchMomentSingletonErrorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.MomentConstruction
open scoped BigOperators
/-- The computed coarse feature is needed only on its actual stored support.
Its extension by zero is a proof device, never a dense runtime allocation. -/
theorem singleton_restricted_moment_error {k w : ℕ} (target : Fin k)
    (coarse : Fin w→Fin k) (ci : Function.Injective coarse)
    (F R : Fin w→ℂ) (G : Fin k→Fin k→ℂ) (x : ℂ)
    (ε : ℝ) (ε0 : 0≤ε) (bounded : ∀ j,‖F j‖≤2)
    (eg : ∀ j,‖R j-G target (coarse j)‖≤2*ε)
    (hardware : ‖x-(∑ j,R j*F j)/8‖≤ε) :
    ‖(8:ℂ)*x-(∑ j,G target (coarse j)*F j)‖≤128*(k:ℝ)^2*ε := by
  classical
  let V:=supportedExtension coarse F
  have values (j : Fin w) : V (coarse j)=F j:=supported_extension_apply coarse ci F j
  have zero : ∀ i,(∀ j,i≠coarse j) → V i=0 := by
    intro i outside
    have absent : ¬∃ j,coarse j=i := by rintro ⟨j,equal⟩;exact outside j equal.symm
    simp [V,supportedExtension,absent]
  have normBound : ∀ i,‖V i‖≤2 := by
    intro i
    by_cases present : ∃ j,coarse j=i
    · simpa only [V,supportedExtension,dif_pos present] using bounded (Classical.choose present)
    · simp [V,supportedExtension,present]
  have estimate:=singleton_taylor_moment_error target coarse ci V G R x ε ε0 normBound zero eg
    (by simpa only [values] using hardware)
  have exactSum : (∑ j,G target j*V j)=∑ j,G target (coarse j)*F j := by
    rw [product_support_reindex coarse ci (G target) V zero]
    simp only [values]
  rwa [exactSum] at estimate
#print axioms singleton_restricted_moment_error
end NLARootBatch.MomentConstruction
end
