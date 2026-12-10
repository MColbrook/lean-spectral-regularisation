module

public import SpectralRegularisation.Implementation.RootSeedRowUpdateOutputWork
public import SpectralRegularisation.Implementation.RootSeedPoleAssignmentWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine
open DeterministicSpectralRegularisation NLAPolynomialDegree Matrix Polynomial
open NLARootSeedCoefficientMatrix NLARootSeedRowInterpolation NLARootSeedPoleAssignment
open scoped BigOperators

theorem descendingWords_meaning (initial : MachineState) (H : CMatrix (initial.indices 0)) (target : ℂ[X])
    (hP : ∀ j < initial.indices 0, readComplex initial.memory (initial.indices 26) j=H.charpoly.coeff j)
    (hF : ∀ j < initial.indices 0, readComplex initial.memory (initial.indices 91050) j=target.coeff j) (j : Fin (initial.indices 0)) :
    descendingWords initial j.val=descendingDifference H target j := by
  unfold descendingWords descendingDifference
  rw [hP _ (by omega),hF _ (by omega)]

theorem rowWords_meaning (initial : MachineState) (H : CMatrix (initial.indices 0)) (target : ℂ[X])
    (hP : ∀ j < initial.indices 0, readComplex initial.memory (initial.indices 26) j=H.charpoly.coeff j)
    (hF : ∀ j < initial.indices 0, readComplex initial.memory (initial.indices 91050) j=target.coeff j)
    (hInverse : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (initial.indices 30)
      initial.memory=(candidateCoefficientMatrix H)⁻¹) (col : Fin (initial.indices 0)) :
    rowWords initial col.val=correctionRow H target col := by
  unfold rowWords correctionRow Matrix.vecMul
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  rw [descendingWords_meaning initial H target hP hF j]
  have hi := congrFun (congrFun hInverse j) col
  have hi' : readComplex initial.memory (initial.indices 30)
      (initial.indices 0*j.val+col.val)=((candidateCoefficientMatrix H)⁻¹) j col := by
    simpa only [NLARootSeedKrylovWordBridge.matrixWords,
      NLAMonicDivisionMachine.readComplex,readComplex,Nat.mul_comm] using hi
  rw [hi']

theorem Output.row_meaning {initial final : MachineState} (h : Output initial final)
    (H : CMatrix (initial.indices 0)) (target : ℂ[X])
    (hP : ∀ j < initial.indices 0, readComplex initial.memory (initial.indices 26) j=H.charpoly.coeff j)
    (hF : ∀ j < initial.indices 0, readComplex initial.memory (initial.indices 91050) j=target.coeff j)
    (hInverse : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (initial.indices 30)
      initial.memory=(candidateCoefficientMatrix H)⁻¹) :
    (fun j : Fin (initial.indices 0) => readComplex final.memory (final.indices 33) j.val)=
      correctionRow H target := by
  funext j
  rw [h.row,h.data.row j.val j.isLt]
  exact rowWords_meaning initial H target hP hF hInverse j

theorem Output.matrix_meaning {initial final : MachineState} (h : Output initial final)
    (H : CMatrix (initial.indices 0)) (target : ℂ[X]) (hpos : 0 < initial.indices 0)
    (hH : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (initial.indices 16)
      initial.memory=H)
    (hP : ∀ j < initial.indices 0, readComplex initial.memory (initial.indices 26) j=H.charpoly.coeff j)
    (hF : ∀ j < initial.indices 0, readComplex initial.memory (initial.indices 91050) j=target.coeff j)
    (hInverse : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (initial.indices 30)
      initial.memory=(candidateCoefficientMatrix H)⁻¹) :
    NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (final.indices 34) final.memory=
      assignedRowMatrix H hpos (correctionRow H target) := by
  classical
  ext row col
  have hv := h.data.updated row.val row.isLt col.val col.isLt
  have hi := congrFun (congrFun hH row) col
  have hi' : readComplex initial.memory (initial.indices 16)
      (initial.indices 0*row.val+col.val)=H row col := by
    simpa only [NLARootSeedKrylovWordBridge.matrixWords,
      NLAMonicDivisionMachine.readComplex,readComplex,Nat.mul_comm] using hi
  have hg : readComplex final.memory (final.indices 34)
      (initial.indices 0*row.val+col.val)=H row col+
        if row.val=0 then correctionRow H target col else 0 := by
    rw [h.updated,hv,hi',rowWords_meaning initial H target hP hF hInverse col]
  change readComplex final.memory (final.indices 34) (row.val*initial.indices 0+col.val)=_
  rw [Nat.mul_comm row.val (initial.indices 0),hg]
  by_cases hr : row.val=0
  · have hr' : row=(⟨0,hpos⟩ : Fin (initial.indices 0)) := Fin.ext hr
    subst row
    simp only [assignedRowMatrix,Matrix.updateRow_self,Pi.add_apply,if_true]
  · have hr' : row≠(⟨0,hpos⟩ : Fin (initial.indices 0)) := by
      intro heq
      exact hr (congrArg Fin.val heq)
    simp only [assignedRowMatrix,Matrix.updateRow_ne hr',if_neg hr,add_zero]

theorem Output.charpoly_meaning {initial final : MachineState} (h : Output initial final)
    (H : CMatrix (initial.indices 0)) (target : ℂ[X]) (hpos : 0 < initial.indices 0)
    (hH : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (initial.indices 16)
      initial.memory=H)
    (hP : ∀ j < initial.indices 0, readComplex initial.memory (initial.indices 26) j=H.charpoly.coeff j)
    (hF : ∀ j < initial.indices 0, readComplex initial.memory (initial.indices 91050) j=target.coeff j)
    (hInverse : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (initial.indices 30)
      initial.memory=(candidateCoefficientMatrix H)⁻¹)
    (hUnit : IsUnit (NLARootSeedKrylov.krylovMatrix H))
    (hMonic : target.Monic) (hDegree : target.natDegree=initial.indices 0) :
    (NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (final.indices 34) final.memory).charpoly=
      target := by
  rw [h.matrix_meaning H target hpos hH hP hF hInverse]
  exact assigned_correction_charpoly H hpos hUnit target hMonic hDegree

end NLARootSeedRowUpdateMachine
end
