module

public import SpectralRegularisation.Implementation.RootBatchNormalizedOriginalTargetActionsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedCofactorMeaningWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision
  NLAResolventVectorAlgebra NLAResolventVectorDerivatives NLAResolventTrueVectors NLAResolventVectorAccuracy
def actualLeftScale {n r s:ℕ} (D:SourceData n r s) (i:Fin n):ℝ:=((2:ℝ)^NLARootRealDyadicCount.ceiling (rowLength D.W₀ i))⁻¹
theorem actual_right_row_action {n r s:ℕ} (D:SourceData n r s) (a:MachineState) (z:ℂ) (i:Fin n) (row:ℕ) (j:Fin r) (P:ℝ)
    (dim:a.indices 143000=r)
    (A:∀ k:Fin r,NLAPolynomialDegree.readComplex a.memory (a.indices 132754+2*row*a.indices 143000) k.val=scaledNumeratorEntry false D i k.val)
    (C:∀ k:Fin r,compactValue a false k.val=(rightSmall D.eigenvals z D.Q D.F D.S).adjugate k j/(P:ℂ)):
    originalTerm a false row/(z-D.eigenvals i)=((P⁻¹:ℝ):ℂ)*originalRightCofactorCoordinates D z j i 0:=by
  apply Eq.trans _ (normalized_original_right D z j i P)
  congr 1
  unfold originalTerm
  rw [show (∑ k∈Finset.range (a.indices 143000),NLAPolynomialDegree.readComplex a.memory (a.indices 132754+2*row*a.indices 143000) k*compactValue a false k)=
    ∑ k:Fin r,NLAPolynomialDegree.readComplex a.memory (a.indices 132754+2*row*a.indices 143000) k.val*compactValue a false k.val by rw [←dim];exact (Fin.sum_univ_eq_sum_range (fun k=>NLAPolynomialDegree.readComplex a.memory (a.indices 132754+2*row*a.indices 143000) k*compactValue a false k) (a.indices 143000)).symm]
  apply Finset.sum_congr rfl; intro k _
  rw [A k,C k];simp [scaledNumeratorEntry,rawNumeratorEntry,k.isLt]
theorem actual_left_row_action {n r s:ℕ} (D:SourceData n r s) (a:MachineState) (z:ℂ) (i:Fin n) (row:ℕ) (j:Fin s) (P:ℝ)
    (dim:a.indices 143000=s)
    (A:∀ k:Fin s,NLAPolynomialDegree.readComplex a.memory (a.indices 132754+2*row*a.indices 143000) k.val=scaledNumeratorEntry true D i k.val)
    (C:∀ k:Fin s,compactValue a true k.val=star ((leftSmall D.eigenvals z D.Q D.F D.S).adjugate j k)/(P:ℂ)):
    originalTerm a true row/(star z-star (D.eigenvals i))=((P⁻¹:ℝ):ℂ)*originalLeftCofactorCoordinates D z j (actualLeftScale D) i 0:=by
  apply Eq.trans _ (normalized_original_left D z j i P (actualLeftScale D))
  congr 1
  unfold originalTerm
  rw [show (∑ k∈Finset.range (a.indices 143000),NLAPolynomialDegree.readComplex a.memory (a.indices 132754+2*row*a.indices 143000) k*compactValue a true k)=
    ∑ k:Fin s,NLAPolynomialDegree.readComplex a.memory (a.indices 132754+2*row*a.indices 143000) k.val*compactValue a true k.val by rw [←dim];exact (Fin.sum_univ_eq_sum_range (fun k=>NLAPolynomialDegree.readComplex a.memory (a.indices 132754+2*row*a.indices 143000) k*compactValue a true k) (a.indices 143000)).symm]
  apply Finset.sum_congr rfl; intro k _
  rw [A k,C k];simp [scaledNumeratorEntry,rawNumeratorEntry,actualLeftScale,k.isLt]
end NLARootBatch.Packed
end
