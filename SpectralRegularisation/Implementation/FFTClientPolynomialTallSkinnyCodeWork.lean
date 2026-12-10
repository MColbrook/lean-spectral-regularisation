module

/- Attributed source port of PolynomialTallSkinnyCodeWork; original pinned source SHA256 f0fc8f024b66dc3c11c73032110e2f7fc07e08d6b48c14f10f2f88380a70a8ae. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyCorrectCallerWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTileCodeWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyCode
open NLAFFTClientPolynomialTallSkinnyProgram
variable {q R : ℕ}

theorem tallSkinnyProgram_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (tallSkinnyProgram K scheme).length=
      (NLAFFTClientPolynomialMatrixCoefficientProgram.coefficientProgram K scheme).length+707 := by
  simp [tallSkinnyProgram,List.range_succ,block,call,NLANaturalIndexCode.program_length,
    setupAssignments,zeroAssignments,rowCoverAssignments,saveRowAssignments,
    innerCoverAssignments,saveInnerAssignments,innerInitialAssignments,leftAssignments,
    rightAssignments,productAssignments,innerAdvanceAssignments,outerAdvanceAssignments,
    returnAssignments,NLANaturalTileCover.coverProgram_length,NLAZeroWordArray.zeroProgram_length,
    NLABatchedPolynomialWindowExecution.panelProgram_length,
    NLAFFTClientPolynomialProductTileCode.productTileProgram_length,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end NLAFFTClientPolynomialTallSkinnyCode

