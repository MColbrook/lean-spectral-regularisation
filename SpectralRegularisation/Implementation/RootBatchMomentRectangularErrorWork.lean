module

public import SpectralRegularisation.Implementation.RootBatchMomentPairValueErrorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.MomentConstruction
open scoped BigOperators
/-- A proof-only extension of a measured rectangle. Outside that rectangle
the exact Gram matrix is used. It is never evaluated by the machine. -/
def extendMomentRectangle {k m w : ℕ} (fine : Fin m→Fin k) (coarse : Fin w→Fin k)
    (G : Fin k→Fin k→ℂ) (R : Fin m→Fin w→ℂ) (i j : Fin k) : ℂ := by
  classical
  exact if hf:∃ a,fine a=i then
    if hc:∃ b,coarse b=j then R (Classical.choose hf) (Classical.choose hc) else G i j
  else G i j
theorem extend_moment_rectangle_apply {k m w : ℕ}
    (fine : Fin m→Fin k) (coarse : Fin w→Fin k)
    (fi : Function.Injective fine) (ci : Function.Injective coarse)
    (G : Fin k→Fin k→ℂ) (R : Fin m→Fin w→ℂ) (a : Fin m) (b : Fin w) :
    extendMomentRectangle fine coarse G R (fine a) (coarse b)=R a b := by
  classical
  have hf : ∃ i,fine i=fine a := ⟨a,rfl⟩
  have hc : ∃ j,coarse j=coarse b := ⟨b,rfl⟩
  simp only [extendMomentRectangle,dif_pos hf,dif_pos hc]
  rw [fi (Classical.choose_spec hf),ci (Classical.choose_spec hc)]
theorem extend_moment_rectangle_accuracy {k m w : ℕ}
    (fine : Fin m→Fin k) (coarse : Fin w→Fin k)
    (G : Fin k→Fin k→ℂ) (R : Fin m→Fin w→ℂ) (ε : ℝ) (ε0 : 0≤ε)
    (eg : ∀ i j,‖R i j-G (fine i) (coarse j)‖≤2*ε) :
    ∀ i j,‖extendMomentRectangle fine coarse G R i j-G i j‖≤2*ε := by
  classical
  intro i j
  by_cases hf : ∃ a,fine a=i
  · by_cases hc : ∃ b,coarse b=j
    · simp only [extendMomentRectangle,dif_pos hf,dif_pos hc]
      simpa only [Classical.choose_spec hf,Classical.choose_spec hc] using
        eg (Classical.choose hf) (Classical.choose hc)
    · simp only [extendMomentRectangle,dif_pos hf,dif_neg hc,sub_self,norm_zero]
      positivity
  · simp only [extendMomentRectangle,dif_neg hf,sub_self,norm_zero]
    positivity
/-- Rectangular cache accuracy suffices for the full intended Gram moment.
No unmeasured global approximate matrix is required as an assumption. -/
theorem natural_rectangular_moment_error {k m w : ℕ}
    (fine : Fin m→Fin k) (coarse : Fin w→Fin k)
    (fi : Function.Injective fine) (ci : Function.Injective coarse)
    (U V : Fin k→ℂ) (u x : ℕ→ℂ) (G : Fin k→Fin k→ℂ) (R : Fin m→Fin w→ℂ)
    (ε : ℝ) (ε0 : 0≤ε) (hu : ∀ i,‖U i‖≤2) (hv : ∀ i,‖V i‖≤2)
    (uZero : ∀ i,(∀ j,i≠fine j) → U i=0)
    (vZero : ∀ i,(∀ j,i≠coarse j) → V i=0)
    (uWords : ∀ i : Fin m,u i.val=U (fine i))
    (eg : ∀ i j,‖R i j-G (fine i) (coarse j)‖≤2*ε)
    (hardware : ∀ i : Fin m,‖x i.val-(∑ j,R i j*V (coarse j))/8‖≤ε) :
    ‖(8:ℂ)*(∑ i∈Finset.range m,star (u i)*x i)-
      (∑ i,∑ j,star (U i)*G i j*V j)‖≤128*(k:ℝ)^2*ε := by
  let Gq:=extendMomentRectangle fine coarse G R
  apply natural_supported_moment_error fine coarse fi ci U V u x G Gq ε ε0 hu hv uZero vZero uWords
  · exact extend_moment_rectangle_accuracy fine coarse G R ε ε0 eg
  · intro i
    simpa only [Gq,extend_moment_rectangle_apply fine coarse fi ci] using hardware i
#print axioms extend_moment_rectangle_apply
#print axioms extend_moment_rectangle_accuracy
#print axioms natural_rectangular_moment_error
end NLARootBatch.MomentConstruction
end
