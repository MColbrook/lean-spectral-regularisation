module

public import SpectralRegularisation.Implementation.RootOldPoleDiscriminantWork

@[expose] public section

/-! The actual seed gap gives the exact paper discriminant lower bound.
The accepted ordered-pair product identity and diagonalization charpoly
identity are reused with attribution, including repeated-root domains. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleSeedDiscriminant
open DeterministicSpectralRegularisation Matrix Polynomial
open scoped BigOperators Matrix.Norms.L2Operator

theorem erased_difference_lower {n : ℕ} (values : Fin n → ℂ) (gap : ℝ) (hg : 0 ≤ gap)
    (hDifference : ∀ i j,i≠j → gap ≤ ‖values i-values j‖) (i : Fin n) :
    gap^(n-1) ≤ ∏ j∈Finset.univ.erase i,‖values i-values j‖ := by
  classical
  calc
    _=∏ _j∈(Finset.univ : Finset (Fin n)).erase i,gap := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod₀
      · intro j _;exact hg
      · intro j hj
        exact hDifference i j (Finset.ne_of_mem_erase hj).symm

theorem root_difference_lower {n : ℕ} (values : Fin n → ℂ) (gap : ℝ) (hg : 0 ≤ gap)
    (hDifference : ∀ i j,i≠j → gap ≤ ‖values i-values j‖) :
    gap^(n*(n-1)) ≤ ‖rootDifferenceDiscriminant values‖ := by
  classical
  have hNorm:=congrArg norm (off_diagonal_root_product values)
  simp only [norm_prod,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at hNorm
  calc
    _=∏ _i : Fin n,gap^(n-1) := by simp [←pow_mul,Nat.mul_comm]
    _ ≤ ∏ i : Fin n,∏ j∈Finset.univ.erase i,‖values i-values j‖ := by
      apply Finset.prod_le_prod₀
      · intro i _;exact pow_nonneg hg _
      · intro i _;exact erased_difference_lower values gap hg hDifference i
    _=‖rootDifferenceDiscriminant values‖ := hNorm

theorem charpoly_discr_lower {n : ℕ} (hn : 1 ≤ n) (B X Y : CMatrix n) (values : Fin n → ℂ)
    (hYX : Y*X=1) (hB : B=X*diagonal values*Y) (gap : ℝ) (hg : 0 ≤ gap)
    (hDifference : ∀ i j,i≠j → gap ≤ ‖values i-values j‖) :
    gap^(n*(n-1)) ≤ ‖B.charpoly.discr‖ := by
  rw [charpoly_discriminant_eq_root_differences hn B values (charpoly_of_diagonalization B X Y values hYX hB)]
  exact root_difference_lower values gap hg hDifference

theorem paper_G0_lower {n : ℕ} (hn : 1 ≤ n) (B X Y : CMatrix n) (values : Fin n → ℂ)
    (hYX : Y*X=1) (hB : B=X*diagonal values*Y) (delta : ℝ) (hd : 0 < delta)
    (hDifference : ∀ i j,i≠j → delta/(8*(n:ℝ)) ≤ ‖values i-values j‖) :
    16*((delta/(8*(n:ℝ)))^(n*(n-1))/16) ≤ ‖B.charpoly.discr‖ := by
  have hN : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h:=charpoly_discr_lower hn B X Y values hYX hB (delta/(8*(n:ℝ))) (by positivity) hDifference
  calc
    16*((delta/(8*(n:ℝ)))^(n*(n-1))/16)=(delta/(8*(n:ℝ)))^(n*(n-1)) := by ring
    _ ≤ _ := h

theorem derivative_lower {n : ℕ} (B X Y : CMatrix n) (values : Fin n → ℂ)
    (hYX : Y*X=1) (hB : B=X*diagonal values*Y) (gap : ℝ) (hg : 0 ≤ gap)
    (hDifference : ∀ i j,i≠j → gap ≤ ‖values i-values j‖) (i : Fin n) :
    gap^(n-1) ≤ ‖B.charpoly.derivative.eval (values i)‖ := by
  rw [charpoly_derivative_eval_eigenvalue B X Y values hYX hB,norm_prod]
  exact erased_difference_lower values gap hg hDifference i

end NLARootOldPoleSeedDiscriminant
end
