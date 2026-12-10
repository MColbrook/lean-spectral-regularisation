module

public import SpectralRegularisation.Implementation.RootSeedOriginalBasisWork

@[expose] public section

/-! Certificates at the boundary between the executed seed prefix and its
final ordinary matrix products. Every recurrence, gap and norm premise is
an explicit obligation on the actually stored matrices, not a Main input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedOriginalCertificate
open Matrix DeterministicSpectralRegularisation
  NLARootSeedTriangularSubstitutionAlgebra NLARootSeedTriangularSubstitutionBounds
  NLARootSeedTriangularSubstitutionDyadic NLARootSeedOriginalBasis
open scoped BigOperators Matrix.Norms.L2Operator

theorem inverse_eq {n : ℕ} (S V : CMatrix n) (hS : S.IsUpperTriangular)
    (hOne : ∀ i,S i i=1) (hVS : V*S=1) : V=S⁻¹ := by
  have hSV := (substitution_inverse S hS hOne).1
  calc
    V=V*(S*S⁻¹) := by rw [hSV,mul_one]
    _=(V*S)*S⁻¹ := (mul_assoc _ _ _).symm
    _=S⁻¹ := by rw [hVS,one_mul]

theorem triangular_condition_cap {n : ℕ} (hn : 2 ≤ n) (L : ℕ) (delta : ℝ)
    (hd : 0 < delta) (hu : delta ≤ 1) (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L)
    (T S V : CMatrix n) (values : Fin n → ℂ) (hNorm : ‖T‖ ≤ 4)
    (hS : S.IsUpperTriangular) (hOne : ∀ i,S i i=1) (hVS : V*S=1)
    (hValues : ∀ i,values i=T i i)
    (hPairwise : ∀ i j : Fin n,i≠j → delta/(8*(n:ℝ)) ≤ ‖values i-values j‖)
    (hRecurrence : ∀ i j : Fin n,i < j →
      (values j-T i i)*S i j=∑ k : Fin n,if i < k then T i k*S k j else 0) :
    (51/50:ℝ)*(‖S‖*‖V‖) ≤ (2:ℝ)^((256*n*L)^8) := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hGap : ∀ i j : Fin n,i < j → delta/(8*(n:ℝ)) ≤ ‖values j-T i i‖ := by
    intro i j hij
    rw [←hValues i]
    exact hPairwise j i (ne_of_gt hij)
  have hBounds := inverse_and_condition_bound T S values 4 (delta/(8*(n:ℝ)))
    (by norm_num) (by positivity) hS hOne
    (fun i j => (NLAResolventCofactorCaps.entry_le_operatorNorm T i j).trans hNorm)
    hGap hRecurrence
  rw [inverse_eq S V hS hOne hVS]
  exact (mul_le_mul_of_nonneg_left hBounds.2.2 (by norm_num : (0:ℝ) ≤ 51/50)).trans
    (condition_cap n L delta hn hd hu hCover)

theorem seed_algebra {n : ℕ} (R L U W T S V : CMatrix n) (values : Fin n → ℂ)
    (hRL : R*L=1) (hLR : L*R=1) (hUW : U*W=1) (hWU : W*U=1)
    (hT : T.IsUpperTriangular) (hS : S.IsUpperTriangular) (hOne : ∀ i,S i i=1)
    (hVS : V*S=1) (hValues : ∀ i,values i=T i i)
    (hRecurrence : ∀ i j : Fin n,i < j →
      (values j-T i i)*S i j=∑ k : Fin n,if i < k then T i k*S k j else 0) :
    (R*U*S)*(V*W*L)=1 ∧ (V*W*L)*(R*U*S)=1 ∧
      R*U*T*W*L=(R*U*S)*Matrix.diagonal values*(V*W*L) := by
  have hV := inverse_eq S V hS hOne hVS
  have hDiagonal := substitution_diagonalization T S values hT hS hOne hValues hRecurrence
  have hInverse := composed_inverses R L U W S V hRL hLR hUW hWU (by rw [hV];exact hDiagonal.1) hVS
  exact ⟨hInverse.1,hInverse.2,composed_diagonalization R L U W S V T values (by rw [hV];exact hDiagonal.2.2)⟩

theorem seed_certificate {n : ℕ} (hn : 2 ≤ n) (level : ℕ) (delta : ℝ)
    (hd : 0 < delta) (hu : delta ≤ 1) (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^level)
    (A H Hrow R L U W T Tshift S V : CMatrix n) (values : Fin n → ℂ)
    (hA : ‖A‖ ≤ 1) (hRL : R*L=1) (hLR : L*R=1) (hUW : U*W=1) (hWU : W*U=1)
    (hR : ‖R‖ ≤ 100/99) (hL : ‖L‖ ≤ 1) (hU : ‖U‖ ≤ 1) (hW : ‖W‖ ≤ 128/127)
    (hRow : Hrow=U*T*W) (hBase : ‖R*H*L-A‖ < delta/32)
    (hUpdate : ‖Hrow-H‖ ≤ delta/512) (hShift : ‖Tshift-T‖ ≤ delta/8)
    (hNorm : ‖Tshift‖ ≤ 4) (hT : Tshift.IsUpperTriangular)
    (hS : S.IsUpperTriangular) (hOne : ∀ i,S i i=1) (hVS : V*S=1)
    (hValues : ∀ i,values i=Tshift i i)
    (hPairwise : ∀ i j : Fin n,i≠j → delta/(8*(n:ℝ)) ≤ ‖values i-values j‖)
    (hRecurrence : ∀ i j : Fin n,i < j →
      (values j-Tshift i i)*S i j=∑ k : Fin n,if i < k then Tshift i k*S k j else 0) :
    let B := R*U*Tshift*W*L
    let X := R*U*S
    let Y := V*W*L
    X*Y=1 ∧ Y*X=1 ∧ B=X*Matrix.diagonal values*Y ∧
      ‖B-A‖ < delta/4 ∧ ‖B‖ ≤ 2 ∧ B.charpoly.Separable ∧
      0 < spectralGap B ∧ delta/(8*(n:ℝ)) ≤ spectralGap B ∧
      ‖X‖*‖Y‖ ≤ (2:ℝ)^((256*n*level)^8) ∧
      eigenbasisConditionNumber B ≤ (2:ℝ)^((256*n*level)^8) := by
  dsimp only
  have ha := seed_algebra R L U W Tshift S V values hRL hLR hUW hWU hT hS hOne hVS hValues hRecurrence
  have he := perturbation_bound A H Hrow R L U W T Tshift delta hd hRow hR hL hU hW hBase hUpdate hShift
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hg := simple_and_gap hn (R*U*Tshift*W*L) (R*U*S) (V*W*L) values
    (delta/(8*(n:ℝ))) (by positivity) ha.2.1 ha.2.2 hPairwise
  have hc := (composed_condition_bound R L U W S V hR hL hU hW).trans
    (triangular_condition_cap hn level delta hd hu hCover Tshift S V values hNorm hS hOne hVS hValues hPairwise hRecurrence)
  exact ⟨ha.1,ha.2.1,ha.2.2,he,output_norm A _ delta hA hu he,hg.1,hg.2.1,hg.2.2,hc,
    (conditionNumber_le_given_basis _ _ _ values ha.1 ha.2.1 ha.2.2).trans hc⟩

end NLARootSeedOriginalCertificate
end
