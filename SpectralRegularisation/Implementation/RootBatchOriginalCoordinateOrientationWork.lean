module

public import SpectralRegularisation.Implementation.RootBatchOriginalSourceIdealsWork
public import SpectralRegularisation.Implementation.RootBatchOriginalOrientationGainWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open Matrix NLARootGeneralCandidate NLAResolventTrueVectors NLAResolventVectorAccuracy NLARootBatch.Gather
structure RightSourceRow {n r s : ℕ} (row : PaperRow n) (D : SourceData n r s) (z : ℂ) (j : Fin r) (scale : ℝ) where
  perm : Equiv.Perm (Fin n)
  columns : ∀ i,row.original i=qrSourceColumn D.X₀ (perm i)
  coordinates : ∀ i,row.coordinates i=((scale⁻¹:ℝ):ℂ)*originalRightCofactorCoordinates D z j (perm i) 0
structure LeftSourceRow {n r s : ℕ} (row : PaperRow n) (D : SourceData n r s) (z : ℂ) (j : Fin s) (scale : ℝ) where
  perm : Equiv.Perm (Fin n)
  d : Fin n→ℝ
  positive : ∀ i,0<d i
  columns : ∀ i,row.original i=qrSourceColumn (normalizedLeftBasis D d) (perm i)
  coordinates : ∀ i,row.coordinates i=((scale⁻¹:ℝ):ℂ)*originalLeftCofactorCoordinates D z j d (perm i) 0
theorem RightSourceRow.oriented {n r s : ℕ} {row : PaperRow n} {D : SourceData n r s} {z : ℂ} {j : Fin r} {p : ℝ}
    (src : RightSourceRow row D z j p) : conjugateVector row.ideal=((p⁻¹:ℝ):ℂ) • colVec (sourceRight D z j):=by
  rw [row.right_source D z j src.perm p src.columns src.coordinates]
  ext i;change star (((p⁻¹:ℝ):ℂ)*sourceRight D z j i 0)=((p⁻¹:ℝ):ℂ)*star (sourceRight D z j i 0)
  simp [star_mul',mul_comm,Complex.star_def]
theorem LeftSourceRow.oriented {n r s : ℕ} {row : PaperRow n} {D : SourceData n r s} {z : ℂ} {j : Fin s} {p : ℝ}
    (src : LeftSourceRow row D z j p) : row.ideal=((p⁻¹:ℝ):ℂ) • rowVec (sourceLeft D z j):=
  row.left_source D z j src.d src.positive src.perm p src.columns src.coordinates
end NLARootBatch.Packed
end
