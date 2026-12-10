module

public import SpectralRegularisation.Implementation.RootSeedTriangularSubstitutionDyadicWork

@[expose] public section

/-! Return the computed triangular seed to the original matrix coordinates.
All norms below are the complex Euclidean operator norm. The reduction and
physical Gram--Schmidt bounds are retained separately, including W<=128/127.
The actual execution connection is proved in the separate seed constructor. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedOriginalBasis
open Matrix DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

theorem sandwich_norm {n : ℕ} (P M Q : CMatrix n) :
    ‖P*M*Q‖ ≤ (‖P‖*‖Q‖)*‖M‖ := by
  calc
    _ ≤ (‖P‖*‖M‖)*‖Q‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _=(‖P‖*‖Q‖)*‖M‖ := by ring

theorem outer_norms {n : ℕ} (R L U W : CMatrix n)
    (hR : ‖R‖ ≤ 100/99) (hL : ‖L‖ ≤ 1) (hU : ‖U‖ ≤ 1) (hW : ‖W‖ ≤ 128/127) :
    ‖R‖*‖L‖ ≤ 100/99 ∧ ‖R*U‖*‖W*L‖ ≤ 51/50 := by
  have hRU : ‖R*U‖ ≤ 100/99 := (norm_mul_le _ _).trans (by
    have h := mul_le_mul hR hU (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 100/99)
    simpa only [mul_one] using h)
  have hWL : ‖W*L‖ ≤ 128/127 := (norm_mul_le _ _).trans (by
    have h := mul_le_mul hW hL (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 128/127)
    simpa only [mul_one] using h)
  refine ⟨?_,?_⟩
  · have h := mul_le_mul hR hL (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 100/99)
    simpa only [mul_one] using h
  · exact (mul_le_mul hRU hWL (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 100/99)).trans (by norm_num)

theorem composed_inverses {n : ℕ} (R L U W S V : CMatrix n)
    (hRL : R*L=1) (hLR : L*R=1) (hUW : U*W=1) (hWU : W*U=1)
    (hSV : S*V=1) (hVS : V*S=1) :
    (R*U*S)*(V*W*L)=1 ∧ (V*W*L)*(R*U*S)=1 := by
  constructor
  · calc
      _=R*U*(S*V)*W*L := by simp only [mul_assoc]
      _=1 := by rw [hSV,mul_one,mul_assoc R U W,hUW,mul_one,hRL]
  · calc
      _=V*W*(L*R)*U*S := by simp only [mul_assoc]
      _=1 := by rw [hLR,mul_one,mul_assoc V W U,hWU,mul_one,hVS]

theorem composed_diagonalization {n : ℕ} (R L U W S V T : CMatrix n)
    (values : Fin n → ℂ) (hT : T=S*Matrix.diagonal values*V) :
    R*U*T*W*L=(R*U*S)*Matrix.diagonal values*(V*W*L) := by
  rw [hT]
  simp only [mul_assoc]

theorem composed_condition_bound {n : ℕ} (R L U W S V : CMatrix n)
    (hR : ‖R‖ ≤ 100/99) (hL : ‖L‖ ≤ 1) (hU : ‖U‖ ≤ 1) (hW : ‖W‖ ≤ 128/127) :
    ‖R*U*S‖*‖V*W*L‖ ≤ (51/50:ℝ)*(‖S‖*‖V‖) := by
  have hOuter := (outer_norms R L U W hR hL hU hW).2
  have hX : ‖R*U*S‖ ≤ ‖R*U‖*‖S‖ := norm_mul_le _ _
  have hY : ‖V*W*L‖ ≤ ‖V‖*‖W*L‖ := by
    rw [mul_assoc]
    exact norm_mul_le _ _
  calc
    _ ≤ (‖R*U‖*‖S‖)*(‖V‖*‖W*L‖) :=
      mul_le_mul hX hY (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _=(‖R*U‖*‖W*L‖)*(‖S‖*‖V‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hOuter (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem perturbation_identity {n : ℕ} (A H Hrow R L U W T Tshift : CMatrix n)
    (hRow : Hrow=U*T*W) :
    R*U*Tshift*W*L-A=(R*U)*(Tshift-T)*(W*L)+R*(Hrow-H)*L+(R*H*L-A) := by
  rw [hRow]
  noncomm_ring

theorem perturbation_bound {n : ℕ} (A H Hrow R L U W T Tshift : CMatrix n) (delta : ℝ)
    (hd : 0 < delta) (hRow : Hrow=U*T*W)
    (hR : ‖R‖ ≤ 100/99) (hL : ‖L‖ ≤ 1) (hU : ‖U‖ ≤ 1) (hW : ‖W‖ ≤ 128/127)
    (hBase : ‖R*H*L-A‖ < delta/32) (hUpdate : ‖Hrow-H‖ ≤ delta/512)
    (hShift : ‖Tshift-T‖ ≤ delta/8) : ‖R*U*Tshift*W*L-A‖ < delta/4 := by
  have ho := outer_norms R L U W hR hL hU hW
  have hShiftNorm : ‖(R*U)*(Tshift-T)*(W*L)‖ ≤ (51/50:ℝ)*(delta/8) :=
    (sandwich_norm _ _ _).trans
      (mul_le_mul ho.2 hShift (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 51/50))
  have hUpdateNorm : ‖R*(Hrow-H)*L‖ ≤ (100/99:ℝ)*(delta/512) :=
    (sandwich_norm _ _ _).trans
      (mul_le_mul ho.1 hUpdate (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 100/99))
  have hSum : ‖R*U*Tshift*W*L-A‖ ≤
      ‖(R*U)*(Tshift-T)*(W*L)‖+‖R*(Hrow-H)*L‖+‖R*H*L-A‖ := by
    rw [perturbation_identity A H Hrow R L U W T Tshift hRow]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  nlinarith only [hSum,hShiftNorm,hUpdateNorm,hBase,hd]

theorem output_norm {n : ℕ} (A B : CMatrix n) (delta : ℝ) (hA : ‖A‖ ≤ 1)
    (hu : delta ≤ 1) (hError : ‖B-A‖ < delta/4) : ‖B‖ ≤ 2 := by
  have h := norm_add_le (B-A) A
  rw [sub_add_cancel] at h
  linarith only [h,hA,hu,hError]

theorem simple_and_gap {n : ℕ} (hn : 2 ≤ n) (B X Y : CMatrix n) (values : Fin n → ℂ)
    (d : ℝ) (hd : 0 < d) (hYX : Y*X=1) (hB : B=X*Matrix.diagonal values*Y)
    (hPairwise : ∀ i j : Fin n,i≠j → d ≤ ‖values i-values j‖) :
    B.charpoly.Separable ∧ 0 < spectralGap B ∧ d ≤ spectralGap B := by
  have hInj : Function.Injective values := by
    intro i j he
    by_contra hij
    have h := hPairwise i j hij
    rw [he,sub_self,norm_zero] at h
    exact (not_le_of_gt hd) h
  have hs := spectralGap_is_positive_minimum hn B X Y values hYX hB hInj
  obtain ⟨i,j,hij,hgap⟩ := hs.2.1
  exact ⟨(charpoly_separable_iff_injective B X Y values hYX hB).mpr hInj,hs.1,
    by rw [hgap];exact hPairwise i j hij⟩

end NLARootSeedOriginalBasis
end
