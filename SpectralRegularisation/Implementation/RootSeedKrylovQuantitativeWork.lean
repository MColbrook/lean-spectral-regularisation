module

public import SpectralRegularisation.Implementation.RootSeedKrylovWork
public import SpectralRegularisation.Implementation.RootSeedClippingWork
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! Quantitative determinant lower bounds for the Hessenberg Krylov basis.
Finite products and triangular determinants reuse pinned Mathlib proofs. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedKrylovQuantitative
open DeterministicSpectralRegularisation Matrix NLARootSeedKrylov
open scoped Matrix.Norms.L2Operator

theorem krylov_diagonal_norm_lower {n : ℕ} (H : CMatrix n)
    (hH : upperHessenberg H) (eta : ℝ) (heta : 0≤eta)
    (hSub : ∀i j : Fin n, i.val=j.val+1 → eta≤‖H i j‖) (i : Fin n) :
    eta^i.val≤‖krylovVector H i.val i‖ := by
  have aux : ∀k : ℕ, ∀hk : k<n, eta^k≤‖krylovVector H k ⟨k,hk⟩‖ := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp [krylovVector,firstCoordinate]
    | succ k ih =>
      intro hk
      have hkn : k<n := by omega
      rw [krylov_next_diagonal H hH ⟨k+1,hk⟩ ⟨k,hkn⟩ rfl,norm_mul,pow_succ']
      exact mul_le_mul (hSub _ _ rfl) (ih hkn)
        (pow_nonneg heta k) (norm_nonneg (H ⟨k+1,hk⟩ ⟨k,hkn⟩))
  exact aux i.val i.isLt

theorem krylov_det_norm_lower_sum {n : ℕ} (H : CMatrix n)
    (hH : upperHessenberg H) (eta : ℝ) (heta : 0≤eta)
    (hSub : ∀i j : Fin n, i.val=j.val+1 → eta≤‖H i j‖) :
    eta^(∑i : Fin n, i.val)≤‖(krylovMatrix H).det‖ := by
  rw [krylovMatrix_det H hH,norm_prod]
  have bound : ∀s : Finset (Fin n),
      eta^(∑i∈s, i.val)≤∏i∈s, ‖krylovVector H i.val i‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi,pow_add]
      exact mul_le_mul (krylov_diagonal_norm_lower H hH eta heta hSub i) ih
        (pow_nonneg heta _) (norm_nonneg _)
  exact bound Finset.univ

theorem finite_index_sum (n : ℕ) :
    (∑i : Fin n, i.val)=n*(n-1)/2 := by
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n).trans (Finset.sum_range_id n)

theorem krylov_det_norm_lower {n : ℕ} (H : CMatrix n)
    (hH : upperHessenberg H) (eta : ℝ) (heta : 0≤eta)
    (hSub : ∀i j : Fin n, i.val=j.val+1 → eta≤‖H i j‖) :
    eta^(n*(n-1)/2)≤‖(krylovMatrix H).det‖ := by
  simpa only [finite_index_sum] using krylov_det_norm_lower_sum H hH eta heta hSub

theorem clipped_krylov_det_norm_lower {n : ℕ} (H : CMatrix n)
    (hH : upperHessenberg H) (eta : ℝ) (heta : 0≤eta) :
    eta^(n*(n-1)/2)≤‖(krylovMatrix (NLARootSeedClipping.clippedH H eta)).det‖ := by
  apply krylov_det_norm_lower _ (NLARootSeedClipping.clippedH_upperHessenberg H eta hH)
    eta heta
  intro i j hij
  rw [NLARootSeedClipping.clippedH_on_subdiagonal H eta i j hij]
  exact NLARootSeedClipping.clipValue_norm_lower eta (H i j) heta

end NLARootSeedKrylovQuantitative
end
