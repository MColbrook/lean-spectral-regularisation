module

public import SpectralRegularisation.Implementation.PolynomialTallSkinnyCorrectCallerWork
public import SpectralRegularisation.Implementation.PolynomialProductTileCodeWork

@[expose] public section

noncomputable section
namespace NLAPolynomialTallSkinnyCode
open NLAPolynomialTallSkinnyProgram
variable {q R : ℕ}

theorem tallSkinnyProgram_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (tallSkinnyProgram K scheme).length=
      (NLAPolynomialMatrixCoefficientProgram.coefficientProgram K scheme).length+707 := by
  simp [tallSkinnyProgram,List.range_succ,block,call,NLANaturalIndexCode.program_length,
    setupAssignments,zeroAssignments,rowCoverAssignments,saveRowAssignments,
    innerCoverAssignments,saveInnerAssignments,innerInitialAssignments,leftAssignments,
    rightAssignments,productAssignments,innerAdvanceAssignments,outerAdvanceAssignments,
    returnAssignments,NLANaturalTileCover.coverProgram_length,NLAZeroWordArray.zeroProgram_length,
    NLABatchedPolynomialWindowExecution.panelProgram_length,
    NLAPolynomialProductTileCode.productTileProgram_length,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end NLAPolynomialTallSkinnyCode

