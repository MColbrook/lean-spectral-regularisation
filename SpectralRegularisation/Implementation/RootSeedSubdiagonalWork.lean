module

public import SpectralRegularisation
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-! A dimension-free Euclidean operator bound for a single subdiagonal.
The proof reuses Mathlib's C-star Gram identity and diagonal operator norm;
there is no entry-count factor and no numerical/native execution. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedSubdiagonal
open DeterministicSpectralRegularisation Matrix
open scoped Matrix.Norms.L2Operator

def subdiagonalShift {n : ℕ} (a : Fin n → ℂ) : CMatrix n :=
  fun row col => if row.val=col.val+1 then a col else 0

def shiftWeights {n : ℕ} (a : Fin n → ℂ) (col : Fin n) : ℂ :=
  if col.val+1<n then star (a col)*a col else 0

theorem shift_gram {n : ℕ} (a : Fin n → ℂ) :
    (subdiagonalShift a)ᴴ*subdiagonalShift a=Matrix.diagonal (shiftWeights a) := by
  classical
  ext i j
  change (∑k : Fin n, star (subdiagonalShift a k i)*subdiagonalShift a k j)=_
  by_cases hij : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    by_cases hi : i.val+1<n
    · let next : Fin n := ⟨i.val+1,hi⟩
      calc
        _ = star (subdiagonalShift a next i)*subdiagonalShift a next i := by
          apply Finset.sum_eq_single next
          · intro k _ hne
            have hv : k.val≠i.val+1 := by
              intro hh
              exact hne (Fin.ext hh)
            simp [subdiagonalShift,hv]
          · intro hnot
            exact (hnot (Finset.mem_univ next)).elim
        _ = shiftWeights a i := by simp [subdiagonalShift,shiftWeights,next,hi]
    · rw [show shiftWeights a i=0 by simp [shiftWeights,hi]]
      apply Finset.sum_eq_zero
      intro k _
      have hv : k.val≠i.val+1 := by
        intro hh
        exact hi (hh ▸ k.isLt)
      simp [subdiagonalShift,hv]
  · rw [show Matrix.diagonal (shiftWeights a) i j=0 by simp [Matrix.diagonal,hij]]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k.val=i.val+1
    · have hkj : k.val≠j.val+1 := by
        intro hh
        apply hij
        apply Fin.ext
        omega
      simp [subdiagonalShift,hkj]
    · simp [subdiagonalShift,hki]

theorem shiftWeights_norm_le {n : ℕ} (a : Fin n → ℂ) (bound : ℝ)
    (hb : 0≤bound) (ha : ∀i : Fin n, ‖a i‖≤bound) :
    ‖shiftWeights a‖≤bound^2 := by
  apply (pi_norm_le_iff_of_nonneg (sq_nonneg bound)).mpr
  intro i
  by_cases hi : i.val+1<n
  · simp only [shiftWeights,if_pos hi,norm_mul,norm_star]
    have hh := ha i
    nlinarith [norm_nonneg (a i)]
  · simp [shiftWeights,hi,sq_nonneg bound]

theorem subdiagonalShift_norm_le {n : ℕ} (a : Fin n → ℂ) (bound : ℝ)
    (hb : 0≤bound) (ha : ∀i : Fin n, ‖a i‖≤bound) :
    ‖subdiagonalShift a‖≤bound := by
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (subdiagonalShift a)
  rw [shift_gram,Matrix.l2_opNorm_diagonal] at hn
  have hw := shiftWeights_norm_le a bound hb ha
  nlinarith [norm_nonneg (subdiagonalShift a)]

end NLARootSeedSubdiagonal
end
