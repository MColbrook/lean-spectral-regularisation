module

public import SpectralRegularisation.Implementation.RootSeedKrylovQuantitativeWork

@[expose] public section

/-! Euclidean norm and cofactor bounds for the seed's actual Krylov matrix.
The entry/operator and adjugate estimates reuse the attributed checked
NLAResolventCofactorCaps proofs in the accepted development Core. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedKrylovBounds
open DeterministicSpectralRegularisation Matrix
open NLARootSeedKrylov NLARootSeedKrylovQuantitative
open NLARootSeedClipping NLAResolventCofactorCaps
open scoped Matrix.Norms.L2Operator

theorem krylov_apply_eq_pow_entry {n : ℕ} (H : CMatrix n) (k : ℕ)
    (row : Fin n) (hpos : 0<n) :
    krylovVector H k row=(H^k) row ⟨0,hpos⟩ := by
  classical
  rw [krylovVector_eq_pow_mulVec]
  change (∑col : Fin n, (H^k) row col*firstCoordinate n col)=_
  calc
    _ = (H^k) row ⟨0,hpos⟩*firstCoordinate n ⟨0,hpos⟩ := by
      refine Finset.sum_eq_single (s:=Finset.univ)
        (f:=fun col : Fin n => (H^k) row col*firstCoordinate n col) ⟨0,hpos⟩ ?_ ?_
      · intro col _ hne
        have hv : col.val≠0 := by
          intro hh
          exact hne (Fin.ext hh)
        simp [firstCoordinate,hv]
      · intro hnot
        exact (hnot (Finset.mem_univ (⟨0,hpos⟩ : Fin n))).elim
    _ = _ := by simp [firstCoordinate]

theorem krylov_entry_norm_le {n : ℕ} (H : CMatrix n) (hH : ‖H‖≤2)
    (row col : Fin n) : ‖krylovMatrix H row col‖≤(2:ℝ)^col.val := by
  letI : Nonempty (Fin n) := ⟨row⟩
  have hpos : 0<n := lt_of_le_of_lt (Nat.zero_le row.val) row.isLt
  change ‖krylovVector H col.val row‖≤_
  rw [krylov_apply_eq_pow_entry H col.val row hpos]
  have hp : ‖H‖^col.val≤(2:ℝ)^col.val := by gcongr
  exact (entry_le_operatorNorm (H^col.val) row ⟨0,hpos⟩).trans
    ((norm_pow_le H col.val).trans hp)

theorem krylovMatrix_norm_le {n : ℕ} (H : CMatrix n) (hH : ‖H‖≤2) :
    ‖krylovMatrix H‖≤(n:ℝ)*(2:ℝ)^n := by
  apply operatorNorm_le_card_mul_entry_bound _ _ (by positivity)
  intro row col
  exact (krylov_entry_norm_le H hH row col).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.le_of_lt col.isLt))

theorem inverse_norm_eq {n : ℕ} (A : CMatrix n) :
    ‖A⁻¹‖=‖A.adjugate‖/‖A.det‖ := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv,norm_smul,norm_inv]
  ring

theorem inverse_norm_le {n : ℕ} (A : CMatrix n) (scale d : ℝ)
    (hscale : 1≤scale) (hnscale : (n:ℝ)≤scale) (hA : ‖A‖≤scale^3)
    (hd : 0<d) (hdet : d≤‖A.det‖) :
    ‖A⁻¹‖≤scale^(4*n)/d := by
  have ha := adjugate_operator_cap (N:=n) A scale hscale (Nat.le_refl n) hnscale hA
  have hdetpos : 0<‖A.det‖ := lt_of_lt_of_le hd hdet
  have hscale0 : 0≤scale := le_trans zero_le_one hscale
  calc
    ‖A⁻¹‖=‖A.adjugate‖/‖A.det‖ := inverse_norm_eq A
    _ ≤ scale^(4*n)/‖A.det‖ :=
      div_le_div_of_nonneg_right ha (le_of_lt hdetpos)
    _ ≤ scale^(4*n)/d :=
      (div_le_div_iff₀ hdetpos hd).mpr
        (mul_le_mul_of_nonneg_left hdet (pow_nonneg hscale0 _))

theorem clipped_krylov_inverse_norm_le {n : ℕ} (H : CMatrix n)
    (hH : upperHessenberg H) (hNorm : ‖H‖≤100/99)
    (eta scale : ℝ) (heta : 0<eta) (hSmall : eta≤1/128)
    (hscale : 1≤scale) (hnscale : (n:ℝ)≤scale)
    (hCap : (n:ℝ)*(2:ℝ)^n≤scale^3) :
    ‖(krylovMatrix (clippedH H eta))⁻¹‖≤
      scale^(4*n)/eta^(n*(n-1)/2) := by
  have hn := le_of_lt (clippedH_norm_lt_two H eta (le_of_lt heta) hSmall hNorm)
  exact inverse_norm_le _ scale (eta^(n*(n-1)/2)) hscale hnscale
    ((krylovMatrix_norm_le _ hn).trans hCap) (by positivity)
    (clipped_krylov_det_norm_lower H hH eta (le_of_lt heta))

end NLARootSeedKrylovBounds
end
