module

public import SpectralRegularisation.Implementation.RootSeedGramSchmidtReuseWork
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! Finite prefix invariants for the executed immutable-reference GS loop.
Mathlib's Gram--Schmidt construction and the checked nonzero rescaling
identities are reused with zero repeated credit. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPhysicalGramMath
open InnerProductSpace NLARootSeedGramSchmidt
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def projectionTerm {n : ℕ} (u f : Fin n → E) (j i : Fin n) : E :=
  (inner ℂ (u i) (f j) / ((‖u i‖^2:ℝ):ℂ)) • u i

def partialResidual {n : ℕ} (u f : Fin n → E) (j : Fin n) (k : ℕ) : E :=
  f j - ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), projectionTerm u f j i

theorem partialResidual_zero {n : ℕ} (u f : Fin n → E) (j : Fin n) :
    partialResidual u f j 0 = f j := by
  simp [partialResidual]

theorem prefix_insert {n k : ℕ} (hk : k < n) :
    Finset.univ.filter (fun i : Fin n => i.val < k+1) =
      insert ⟨k,hk⟩ (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
  omega

theorem partialResidual_succ {n k : ℕ} (u f : Fin n → E) (j : Fin n) (hk : k < n) :
    partialResidual u f j (k+1) = partialResidual u f j k-projectionTerm u f j ⟨k,hk⟩ := by
  rw [partialResidual,prefix_insert hk,Finset.sum_insert (by simp)]
  unfold partialResidual
  abel

theorem prefix_at_index {n : ℕ} (j : Fin n) :
    Finset.univ.filter (fun i : Fin n => i.val < j.val) = Finset.Iio j := by
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]
  rfl

theorem partialResidual_complete {n : ℕ} (f : Fin n → E) (c : Fin n → ℂ)
    (hc : ∀ i,c i ≠ 0) (j : Fin n) :
    partialResidual (scaledGram f c) f j j.val = gramSchmidt ℂ f j := by
  rw [partialResidual,prefix_at_index,gramSchmidt_residual_of_scaled f c hc j]
  rfl

theorem completed_residual_positive {n : ℕ} (f : Fin n → E) (c : Fin n → ℂ)
    (hf : LinearIndependent ℂ f) (hc : ∀ i,c i ≠ 0) (j : Fin n) :
    0 < ‖partialResidual (scaledGram f c) f j j.val‖^2 := by
  rw [partialResidual_complete f c hc]
  exact sq_pos_of_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero j hf))

def updatedScale {n : ℕ} (c : Fin n → ℂ) (j : Fin n) (scale : ℝ) : Fin n → ℂ :=
  Function.update c j ((scale:ℂ)⁻¹)

theorem updatedScale_ne_zero {n : ℕ} (c : Fin n → ℂ) (j : Fin n) (scale : ℝ)
    (hc : ∀ i,c i ≠ 0) (hs : 0 < scale) :
    ∀ i,updatedScale c j scale i ≠ 0 := by
  intro i
  by_cases hi : i=j
  · subst i
    simp [updatedScale,ne_of_gt hs]
  · simpa [updatedScale,hi] using hc i

theorem updatedScale_previous {n : ℕ} (f : Fin n → E) (c : Fin n → ℂ)
    (j i : Fin n) (scale : ℝ) (hi : i < j) :
    scaledGram f (updatedScale c j scale) i = scaledGram f c i := by
  simp [scaledGram,updatedScale,ne_of_lt hi]

theorem normalized_completed_residual {n : ℕ} (f : Fin n → E) (c : Fin n → ℂ)
    (hc : ∀ i,c i ≠ 0) (j : Fin n) (scale : ℝ) :
    (scale:ℂ)⁻¹ • partialResidual (scaledGram f c) f j j.val =
      scaledGram f (updatedScale c j scale) j := by
  simp only [partialResidual_complete f c hc,scaledGram,updatedScale,Function.update_self]

end NLARootSeedPhysicalGramMath
end
