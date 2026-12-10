module

public import SpectralRegularisation.Implementation.RootSeedPrefixPropertiesWork
public import SpectralRegularisation.Implementation.SeedOriginalCompleteDimensionsWork

@[expose] public section

/-! The physical prefix facts in the original dimension. The source
reduction, actual row update, physical GS and actual second jitter are
consumed as internally produced certificates, without added oracles. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedOriginalCompletePrefix
open DeterministicSpectralRegularisation Matrix NLAMatrixMemoryRefinement
  NLASeedOriginalCompleteDimensions NLARootSeedPrefixEigenvectors
open scoped BigOperators Matrix.Norms.L2Operator

structure PrefixFacts (raw boundary : MachineState) : Prop where
  rl : mat (raw.indices 0) boundary 18*mat (raw.indices 0) boundary 17=1
  lr : mat (raw.indices 0) boundary 17*mat (raw.indices 0) boundary 18=1
  uw : mat (raw.indices 0) boundary 91063*mat (raw.indices 0) boundary 91064=1
  wu : mat (raw.indices 0) boundary 91064*mat (raw.indices 0) boundary 91063=1
  norm_r : ‖mat (raw.indices 0) boundary 18‖ ≤ 100/99
  norm_l : ‖mat (raw.indices 0) boundary 17‖ ≤ 1
  norm_u : ‖mat (raw.indices 0) boundary 91063‖ ≤ 1
  norm_w : ‖mat (raw.indices 0) boundary 91064‖ ≤ 128/127
  row : mat (raw.indices 0) boundary 34=
    mat (raw.indices 0) boundary 91063*mat (raw.indices 0) boundary 91065*mat (raw.indices 0) boundary 91064
  base_error : ‖mat (raw.indices 0) boundary 18*mat (raw.indices 0) boundary 16*
    mat (raw.indices 0) boundary 17-NLARootSeedInitializedMachine.inputMatrix raw‖ < raw.registers 89/32
  row_error : ‖mat (raw.indices 0) boundary 34-mat (raw.indices 0) boundary 16‖ ≤ raw.registers 89/512
  shift_error : ‖mat (raw.indices 0) boundary 91080-mat (raw.indices 0) boundary 91065‖ ≤ raw.registers 89/8
  shifted_norm : ‖mat (raw.indices 0) boundary 91080‖ ≤ 4
  shifted_upper : (mat (raw.indices 0) boundary 91080).IsUpperTriangular
  diagonal : ∀ i,value (raw.indices 0) boundary i=mat (raw.indices 0) boundary 91080 i i
  gap : ∀ i j : Fin (raw.indices 0),i≠j → raw.registers 89/(8*(raw.indices 0:ℝ)) ≤
    ‖value (raw.indices 0) boundary i-value (raw.indices 0) boundary j‖

theorem row_error {q R : ℕ} {raw coefficient boundary : MachineState}
    (h : NLARootSeedPrefixJitter.Result q R raw coefficient boundary) (hn : 2 ≤ raw.indices 0) :
    ‖mat (raw.indices 0) boundary 34-mat (raw.indices 0) boundary 16‖ ≤ raw.registers 89/512 := by
  have hCount := h.coefficient_output.count
  have hDelta := h.coefficient_output.reals 89 (by decide)
  have hError := NLARootSeedPrefixTargetData.matrix_error_resize (coefficient.indices 0) (raw.indices 0)
    (boundary.indices 34) (coefficient.indices 16) hCount boundary.memory coefficient.memory
    (coefficient.registers 89/512) h.target.row_error
  have hSpan := (NLARootSeedPrefixReductionAllocation.coefficient_reduction_spans h.coefficient_output hn).1
  have hMatrix := NLASeedEigenvectorDirectMeaning.matrix_prefix (raw.indices 0) (coefficient.indices 16)
    (coefficient.indices 31) coefficient.memory boundary.memory hSpan h.target.memory_prefix
  have h16 := h.target.metadata 16 (by decide) (by decide)
  unfold mat
  rw [h16,hMatrix,readMatrix_eq_matrixWords,readMatrix_eq_matrixWords]
  simpa only [hDelta] using hError

theorem prefix_facts {q R : ℕ} {raw coefficient boundary : MachineState}
    (h : NLARootSeedPrefixJitter.Result q R raw coefficient boundary) (hn : 2 ≤ raw.indices 0) :
    PrefixFacts raw boundary := by
  have hBase : ‖mat (raw.indices 0) boundary 18*mat (raw.indices 0) boundary 16*
      mat (raw.indices 0) boundary 17-NLARootSeedInitializedMachine.inputMatrix raw‖ < raw.registers 89/32 := by
    simpa only [mat,readMatrix_eq_matrixWords,NLARootSeedInitializedMachine.inputMatrix,h.reduction.conjugation]
      using h.reduction.error
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,hBase,row_error h hn,?_,?_,?_,?_,?_⟩
  · simpa only [mat,readMatrix_eq_matrixWords] using h.reduction.right_left
  · simpa only [mat,readMatrix_eq_matrixWords] using h.reduction.left_right
  · exact h.uw
  · exact h.wu
  · simpa only [mat,readMatrix_eq_matrixWords] using h.reduction.right_norm
  · simpa only [mat,readMatrix_eq_matrixWords] using h.reduction.left_norm
  · exact h.norm_u
  · exact h.norm_w
  · exact h.conjugation
  · exact h.shift_error
  · exact h.shifted_norm
  · exact h.shifted_upper
  · exact h.values_diagonal
  · exact h.gap

end NLASeedOriginalCompletePrefix
end
