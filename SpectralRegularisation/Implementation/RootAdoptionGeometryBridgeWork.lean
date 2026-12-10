module

public import SpectralRegularisation.Implementation.RootAdoptionRootExecutionWork
public import SpectralRegularisation.Implementation.RootOldPoleRootGeometryWork

@[expose] public section

/-! The already executed dense reference supplies the logical geometry
for the unchanged implicit root consumer. This conversion does not read
or materialize a dense matrix in the root program. Original eta budgets
also imply the older source-transfer accuracy needed for query guards. -/
noncomputable section
set_option autoImplicit false
namespace NLARootAdoptionGeometryBridge
open DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLAResolventTrueVectors
open scoped Matrix.Norms.L2Operator

theorem implicit_geometry {s : MachineState} (h : NLALocalIterationRootGeometry.Geometry s) :
    NLALocalIterationImplicitReference.Geometry s := by
  refine ⟨h.dimension,h.nodes_before,h.core_before,h.left_before,h.right_before,
    h.x_before,h.w_before,h.inverse,?_,h.reference_norm⟩
  change ‖NLALocalIterationStoredReference.rightBasis s*
    NLALocalIterationStoredReference.coordinateMatrix s*
    NLALocalIterationStoredReference.leftBasis s‖ ≤ 2
  rw [←h.represented]
  exact h.current_norm

theorem implicit_current_eq_dense {s : MachineState} (h : NLALocalIterationRootGeometry.Geometry s) :
    NLALocalIterationImplicitReference.currentMatrix s=
      NLALocalIterationStoredReference.currentMatrix s := by
  exact h.represented.symm

theorem eta_le_one (p : Parameters) : eta p ≤ 1 := by
  have hn : (1:ℝ) ≤ p.n := by exact_mod_cast (by have:=p.order;omega : 1≤p.n)
  have hL : (1:ℝ) ≤ p.L := by exact_mod_cast p.level_positive
  have hn2 : (1:ℝ) ≤ (p.n:ℝ)^2 := by nlinarith only [hn]
  have hA : (1:ℝ) ≤ (2:ℝ)^30*(p.n:ℝ)^2 := by
    have hTwo : (1:ℝ) ≤ (2:ℝ)^30 := by norm_num
    simpa only [one_mul] using mul_le_mul hTwo hn2 (by norm_num) (by positivity)
  have hden : (1:ℝ) ≤ (2:ℝ)^30*(p.n:ℝ)^2*(p.L:ℝ) :=
    hA.trans (le_mul_of_one_le_right (by positivity) hL)
  unfold eta
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hden)).2
  simp only [one_mul]
  linarith only [p.delta_half,hden]

theorem adoption_radius_le_transfer {n r s : ℕ} (p : Parameters) (D : SourceData n r s) :
    eta p*(D.H⁻¹)^(100*n) ≤ (D.H⁻¹)^(60*n) := by
  have hH : 0<D.H := by linarith only [D.H_large]
  have hInv0 : 0 ≤ D.H⁻¹ := inv_nonneg.mpr hH.le
  have hInv1 : D.H⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [D.H_large])
  calc
    _ ≤ 1*(D.H⁻¹)^(100*n) :=
      mul_le_mul_of_nonneg_right (eta_le_one p) (pow_nonneg hInv0 _)
    _ ≤ (D.H⁻¹)^(60*n) := by
      rw [one_mul]
      exact pow_le_pow_of_le_one hInv0 hInv1 (by omega : 60*n ≤ 100*n)

end NLARootAdoptionGeometryBridge
end
