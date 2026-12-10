module

public import SpectralRegularisation.Implementation.RootSeedKrylovWork
public import SpectralRegularisation.Implementation.RootSeedSubdiagonalWork

@[expose] public section

/-! Computed square-comparison clipping of the Hessenberg subdiagonal.
All domains and strict inequalities remain explicit. These mathematical
identities do not assert the separately developed array program's execution. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedClipping
open DeterministicSpectralRegularisation Matrix
open NLARootSeedKrylov NLARootSeedSubdiagonal
open scoped Matrix.Norms.L2Operator

def clipValue (eta : ℝ) (z : ℂ) : ℂ :=
  if Complex.normSq z<eta^2 then (eta:ℂ) else z

def clippingCorrection {n : ℕ} (H : CMatrix n) (eta : ℝ) (col : Fin n) : ℂ :=
  if hc : col.val+1<n then
    clipValue eta (H ⟨col.val+1,hc⟩ col)-H ⟨col.val+1,hc⟩ col
  else 0

def clippedH {n : ℕ} (H : CMatrix n) (eta : ℝ) : CMatrix n :=
  H+subdiagonalShift (clippingCorrection H eta)

theorem clipValue_norm_lower (eta : ℝ) (z : ℂ) (heta : 0≤eta) :
    eta≤‖clipValue eta z‖ := by
  unfold clipValue
  split_ifs with hz
  · simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg heta]
  · have hh : eta^2≤‖z‖^2 := by
      simpa only [Complex.normSq_eq_norm_sq] using le_of_not_gt hz
    nlinarith [norm_nonneg z]

theorem clipValue_error_le (eta : ℝ) (z : ℂ) (heta : 0≤eta) :
    ‖clipValue eta z-z‖≤2*eta := by
  unfold clipValue
  split_ifs with hz
  · have hh : ‖z‖<eta := by
      rw [Complex.normSq_eq_norm_sq] at hz
      nlinarith [norm_nonneg z]
    calc
      ‖(eta:ℂ)-z‖≤‖(eta:ℂ)‖+‖z‖ := norm_sub_le _ _
      _ ≤ 2*eta := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg heta]
        linarith
  · simp
    positivity

theorem clippingCorrection_norm_le {n : ℕ} (H : CMatrix n) (eta : ℝ)
    (heta : 0≤eta) (col : Fin n) :
    ‖clippingCorrection H eta col‖≤2*eta := by
  unfold clippingCorrection
  split_ifs with hc
  · exact clipValue_error_le eta _ heta
  · simp
    positivity

theorem clippedH_outside {n : ℕ} (H : CMatrix n) (eta : ℝ)
    (row col : Fin n) (h : row.val≠col.val+1) :
    clippedH H eta row col=H row col := by
  simp [clippedH,Matrix.add_apply,subdiagonalShift,h]

theorem clippedH_on_subdiagonal {n : ℕ} (H : CMatrix n) (eta : ℝ)
    (row col : Fin n) (h : row.val=col.val+1) :
    clippedH H eta row col=clipValue eta (H row col) := by
  have hc : col.val+1<n := by omega
  have heq : (⟨col.val+1,hc⟩ : Fin n)=row := Fin.ext h.symm
  simp only [clippedH,Matrix.add_apply,subdiagonalShift,if_pos h,
    clippingCorrection,dif_pos hc,heq]
  ring

theorem clippedH_correction_norm_le {n : ℕ} (H : CMatrix n)
    (eta : ℝ) (heta : 0≤eta) :
    ‖clippedH H eta-H‖≤2*eta := by
  have hdiff : clippedH H eta-H=subdiagonalShift (clippingCorrection H eta) := by
    unfold clippedH
    abel
  rw [hdiff]
  exact subdiagonalShift_norm_le _ (2*eta) (by positivity)
    (clippingCorrection_norm_le H eta heta)

theorem clippedH_upperHessenberg {n : ℕ} (H : CMatrix n)
    (eta : ℝ) (hH : upperHessenberg H) : upperHessenberg (clippedH H eta) := by
  intro row col hh
  rw [clippedH_outside H eta row col (by omega)]
  exact hH row col hh

theorem clippedH_nonzero_subdiagonal {n : ℕ} (H : CMatrix n)
    (eta : ℝ) (heta : 0<eta) (row col : Fin n) (h : row.val=col.val+1) :
    clippedH H eta row col≠0 := by
  rw [clippedH_on_subdiagonal H eta row col h]
  have hh := clipValue_norm_lower eta (H row col) (le_of_lt heta)
  intro hz
  rw [hz,norm_zero] at hh
  linarith

theorem clippedH_norm_lt_two {n : ℕ} (H : CMatrix n)
    (eta : ℝ) (heta : 0≤eta) (hetaSmall : eta≤1/128)
    (hH : ‖H‖≤100/99) : ‖clippedH H eta‖<2 := by
  have hd := subdiagonalShift_norm_le (clippingCorrection H eta) (2*eta)
    (by positivity) (clippingCorrection_norm_le H eta heta)
  unfold clippedH
  calc
    ‖H+subdiagonalShift (clippingCorrection H eta)‖≤
        ‖H‖+‖subdiagonalShift (clippingCorrection H eta)‖ := norm_add_le _ _
    _ ≤ 100/99+2*eta := add_le_add hH hd
    _ < 2 := by linarith

theorem clipped_krylov_isUnit {n : ℕ} (H : CMatrix n)
    (eta : ℝ) (heta : 0<eta) (hH : upperHessenberg H) :
    IsUnit (krylovMatrix (clippedH H eta)) := by
  exact krylovMatrix_isUnit _ (clippedH_upperHessenberg H eta hH)
    (clippedH_nonzero_subdiagonal H eta heta)

end NLARootSeedClipping
end
