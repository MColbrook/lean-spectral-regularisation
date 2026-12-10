module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.MixedQRGeometry

open scoped BigOperators
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The finite rank map used in the induction in the manuscript's mixed QR lemma. -/
def transport (x x' : Fin n → E) (dual : Fin n → E →L[ℂ] ℂ) (j : Fin n) : E →L[ℂ] E :=
  ContinuousLinearMap.id ℂ E +
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j), (dual i).smulRight (x' i - x i)

def errorSum (x x' : Fin n → E) (dual : Fin n → E →L[ℂ] ℂ) (j : Fin n) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j), ‖dual i‖ * ‖x' i - x i‖

theorem transport_norm (x x' : Fin n → E) (dual : Fin n → E →L[ℂ] ℂ) (j : Fin n) :
    ‖transport x x' dual j - ContinuousLinearMap.id ℂ E‖ ≤ errorSum x x' dual j := by
  classical
  unfold transport errorSum
  rw [add_sub_cancel_left]
  calc
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j), ‖(dual i).smulRight (x' i - x i)‖ := norm_sum_le _ _
    _ = _ := by simp_rw [ContinuousLinearMap.norm_smulRight_apply]

theorem transport_column (x x' : Fin n → E) (dual : Fin n → E →L[ℂ] ℂ) (j k : Fin n)
    (biorthogonal : ∀ i k, dual i (x k) = if i = k then 1 else 0) :
    transport x x' dual j (x k) = if k < j then x' k else x k := by
  classical
  simp [transport, biorthogonal]
  split_ifs <;> simp_all

/-- Pointwise span distance under replacement of the preceding columns.
The coordinate functionals are the biorthogonal dual rows of the reference basis.
No invertibility of the perturbed family is assumed. -/
theorem span_distance (x x' : Fin n → E) (dual : Fin n → E →L[ℂ] ℂ) (j : Fin n)
    (biorthogonal : ∀ i k, dual i (x k) = if i = k then 1 else 0)
    (v : E) (hv : v ∈ Submodule.span ℂ (x' '' {i : Fin n | i < j})) :
    (1 - errorSum x x' dual j) / ‖dual j‖ ≤ ‖x j - v‖ := by
  classical
  let T := transport x x' dual j
  have on := transport_column x x' dual j
  have image : T '' (x '' {i : Fin n | i < j}) = x' '' {i : Fin n | i < j} := by
    ext z
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      change i < j at hi
      refine ⟨i, hi, ?_⟩
      symm
      simpa only [if_pos hi] using on i biorthogonal
    · rintro ⟨i, hi, rfl⟩
      change i < j at hi
      exact ⟨x i, ⟨i, hi, rfl⟩, by simpa only [if_pos hi] using on i biorthogonal⟩
  have mapped : (Submodule.span ℂ (x '' {i : Fin n | i < j})).map T.toLinearMap =
      Submodule.span ℂ (x' '' {i : Fin n | i < j}) := by
    rw [Submodule.map_span]
    exact congrArg (Submodule.span ℂ) image
  have vm : v ∈ (Submodule.span ℂ (x '' {i : Fin n | i < j})).map T.toLinearMap := by
    rw [mapped]; exact hv
  obtain ⟨u, hu, Tu⟩ := vm
  change T u = v at Tu
  have annihilates : Submodule.span ℂ (x '' {i : Fin n | i < j}) ≤
      LinearMap.ker (dual j).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change i < j at hi
    change dual j (x i) = 0
    rw [biorthogonal]
    simp [ne_of_gt hi]
  have du : dual j u = 0 := annihilates hu
  have dj : dual j (x j) = 1 := by simp [biorthogonal]
  have dpositive : 0 < ‖dual j‖ := by
    apply norm_pos_iff.mpr
    intro zero
    rw [zero] at dj
    simpa using dj
  have coordinate : 1 ≤ ‖dual j‖ * ‖x j - u‖ := by
    have h := (dual j).le_opNorm (x j - u)
    simpa [map_sub, dj, du] using h
  have fixes : T (x j) = x j := by simpa [T] using on j biorthogonal
  have difference : T (x j - u) = x j - v := by rw [map_sub, fixes, Tu]
  have small := (transport x x' dual j - ContinuousLinearMap.id ℂ E).le_opNorm (x j - u)
  have normbound := (transport_norm x x' dual j)
  have perturb : ‖T (x j - u) - (x j - u)‖ ≤ errorSum x x' dual j * ‖x j - u‖ := by
    exact small.trans (mul_le_mul_of_nonneg_right normbound (norm_nonneg _))
  have reverse := norm_sub_norm_le (x j - u) (T (x j - u))
  have reverse' : ‖x j - u‖ - ‖T (x j - u)‖ ≤ ‖T (x j - u) - (x j - u)‖ := by
    simpa only [norm_sub_rev] using reverse
  have contraction : (1 - errorSum x x' dual j) * ‖x j - u‖ ≤ ‖x j - v‖ := by
    rw [difference] at perturb reverse'
    nlinarith
  by_cases hsmall : errorSum x x' dual j ≤ 1
  · apply (div_le_iff₀ dpositive).mpr
    have bound := mul_le_mul_of_nonneg_left coordinate (sub_nonneg.mpr hsmall)
    have bound' := mul_le_mul_of_nonneg_left contraction dpositive.le
    nlinarith
  · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) dpositive.le).trans (norm_nonneg _)

end NLARootBatch.MixedQRGeometry
end
