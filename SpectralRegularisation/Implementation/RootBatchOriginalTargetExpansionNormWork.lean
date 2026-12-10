module

public import SpectralRegularisation.Implementation.RootBatchStoredNormalizedTargetActionsWork
public import SpectralRegularisation.Implementation.RootBatchTrueTargetNormParametersWork
public import SpectralRegularisation.Implementation.RootAssemblyQRObservedMatrixDualWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Packed
open Matrix WithLp NLAResolventTrueVectors NLAResolventVectorAccuracy NLARootGeneralCandidate NLAMatrixVectorNormBridge
  NLARootBatch.Gather NLARootMixedQR NLARootBatch.ReferencePrecision
open scoped Matrix.Norms.L2Operator
def targetSourceCoordinate {n r s:ℕ} (side:Bool) (D:SourceData n r s) (z:ℂ) (j:Fin r) (l:Fin s) (P:ℝ) (i:Fin n):ℂ:=
  ((P⁻¹:ℝ):ℂ)*(if side then originalLeftCofactorCoordinates D z l (actualLeftScale D) i 0 else originalRightCofactorCoordinates D z j i 0)
theorem actual_left_basis_column {n r s:ℕ} (D:SourceData n r s) (i:Fin n):
    observedSource true D.X₀ D.W₀ i=qrSourceColumn (normalizedLeftBasis D (actualLeftScale D)) i:=by
  ext k
  change adjointScaledColumn D.W₀ (leftScale D.W₀) i k=(D.W₀ᴴ*Matrix.diagonal (fun j=>(actualLeftScale D j:ℂ))) k i
  rw [scaled_column_entry,Matrix.mul_diagonal]
  simp [actualLeftScale,leftScale,div_eq_mul_inv,Matrix.conjTranspose_apply]
theorem physical_target_expansion {n r s:ℕ} (side:Bool) (D:SourceData n r s) (z:ℂ) (j:Fin r) (l:Fin s)
    (P:ℝ) (pos:0<P) (perm:Equiv.Perm (Fin n)):
    ‖∑ i:Fin n,targetSourceCoordinate side D z j l P (perm i) • observedSource side D.X₀ D.W₀ (perm i)‖=
      actualTargetNorm D z j l side/P:=by
  have sc:‖((P⁻¹:ℝ):ℂ)‖=P⁻¹:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)]
  cases side
  · change ‖∑ i:Fin n,(((P⁻¹:ℝ):ℂ)*originalRightCofactorCoordinates D z j (perm i) 0) • qrSourceColumn D.X₀ (perm i)‖=‖sourceRight D z j‖/P
    rw [source_expansion,norm_smul,sc]
    have h:‖plainColumn (sourceRight D z j)‖=‖sourceRight D z j‖:=by
      rw [column_operator_norm_eq_euclidean];rfl
    change P⁻¹*‖plainColumn (sourceRight D z j)‖=_
    rw [h];ring
  · simp_rw [actual_left_basis_column]
    change ‖∑ i:Fin n,(((P⁻¹:ℝ):ℂ)*originalLeftCofactorCoordinates D z l (actualLeftScale D) (perm i) 0) •
      qrSourceColumn (normalizedLeftBasis D (actualLeftScale D)) (perm i)‖=‖sourceLeft D z l‖/P
    rw [source_expansion,norm_smul,sc]
    have positive (k:Fin n):0<actualLeftScale D k:=by unfold actualLeftScale;positivity
    have eq:normalizedLeftBasis D (actualLeftScale D)*originalLeftCofactorCoordinates D z l (actualLeftScale D)=(sourceLeft D z l)ᴴ:=
      scaled_left_selected_direction D z l _ positive
    rw [eq];change P⁻¹*‖rowVec (sourceLeft D z l)‖=_
    rw [row_norm];ring
end NLARootBatch.Packed
end
