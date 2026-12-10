module

/- Attributed source port of PolynomialProductTileCodeWork; original pinned source SHA256 65250afa4edeeb903eaa611098ee25e99acb944bb715505f5fcaaef8576e03aa. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTileRuntimeWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTileCode
open NLAFFTClientPolynomialProductTileProgram
variable {q R : ℕ}

theorem productTileProgram_length (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    (productTileProgram K scheme).length=
      (NLAFFTClientPolynomialMatrixCoefficientProgram.coefficientProgram K scheme).length+392 := by
  simp [productTileProgram,List.range_succ,block,call,NLANaturalIndexCode.program_length,
    setupAssignments,productAssignments,cropAssignments,accumulateAssignments,returnAssignments,
    NLABatchedPolynomialWindowExecution.panelProgram_length,
    NLAPolynomialTileAccumulateProgram.tileProgram_length,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end NLAFFTClientPolynomialProductTileCode
