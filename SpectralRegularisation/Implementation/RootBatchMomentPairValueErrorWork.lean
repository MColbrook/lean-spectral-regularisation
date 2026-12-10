module

public import SpectralRegularisation.Implementation.RootBatchMomentFinSumWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace NLARootBatch.MomentConstruction
open scoped BigOperators
/-- The paid ordinary dot, indexed by natural counters, has the intended
full Gram moment as its numerical target. Empty supports are included. -/
theorem natural_supported_moment_error {k m w : ℕ}
    (fine : Fin m→Fin k) (coarse : Fin w→Fin k)
    (fineInjective : Function.Injective fine) (coarseInjective : Function.Injective coarse)
    (U V : Fin k→ℂ) (u x : ℕ→ℂ) (G Gq : Fin k→Fin k→ℂ)
    (ε : ℝ) (ε0 : 0≤ε)
    (hu : ∀ i,‖U i‖≤2) (hv : ∀ i,‖V i‖≤2)
    (uZero : ∀ i,(∀ j,i≠fine j) → U i=0)
    (vZero : ∀ i,(∀ j,i≠coarse j) → V i=0)
    (uWords : ∀ i : Fin m,u i.val=U (fine i))
    (eg : ∀ i j,‖Gq i j-G i j‖≤2*ε)
    (hardware : ∀ i : Fin m,
      ‖x i.val-(∑ j,Gq (fine i) (coarse j)*V (coarse j))/8‖≤ε) :
    ‖(8:ℂ)*(∑ i∈Finset.range m,star (u i)*x i)-
      (∑ i,∑ j,star (U i)*G i j*V j)‖≤128*(k:ℝ)^2*ε := by
  have exactDot : (∑ i∈Finset.range m,star (u i)*x i)=
      ∑ i : Fin m,star (U (fine i))*x i.val := by
    rw [← fin_sum_nat m (fun i=>star (u i)*x i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [uWords i]
  rw [exactDot]
  exact supported_packed_moment_error fine coarse fineInjective coarseInjective
    U V (fun i=>x i.val) G Gq ε ε0 hu hv uZero vZero eg hardware
#print axioms natural_supported_moment_error
end NLARootBatch.MomentConstruction
end
