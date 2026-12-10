module

public import SpectralRegularisation.Implementation.PolynomialProductTileRuntimeWork

@[expose] public section

noncomputable section
namespace NLAPolynomialProductTileCode
open NLAPolynomialProductTileProgram
variable {q R : ℕ}

theorem productTileProgram_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (productTileProgram K scheme).length=
      (NLAPolynomialMatrixCoefficientProgram.coefficientProgram K scheme).length+392 := by
  simp [productTileProgram,List.range_succ,block,call,NLANaturalIndexCode.program_length,
    setupAssignments,productAssignments,cropAssignments,accumulateAssignments,returnAssignments,
    NLABatchedPolynomialWindowExecution.panelProgram_length,
    NLAPolynomialTileAccumulateProgram.tileProgram_length,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end NLAPolynomialProductTileCode
