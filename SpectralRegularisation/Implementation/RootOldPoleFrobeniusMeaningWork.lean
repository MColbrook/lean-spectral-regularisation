module

public import SpectralRegularisation.Implementation.VectorSquaredSumLoopWork
public import SpectralRegularisation.Implementation.IndividualCoordinateThresholdMathWork

@[expose] public section

/-! Reuse, with attribution, the checked finite block/interleaved-sum
identities of NLAIndividualCoordinateThreshold. The elementary partition
proofs receive zero repeated credit here. This bridge identifies the exact
paired-word scan with the physical matrix's squared Frobenius norm. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleFrobeniusMeaning
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLAVectorSquaredSumProgram

theorem value_eq_frobenius (n base : ℕ) (memory : ℕ → ℝ) :
    value (n*n) 1 base memory=frobeniusSquared (readMatrix memory base n) := by
  have h := NLAIndividualCoordinateThreshold.frobenius_words n base memory
  rw [NLAIndividualCoordinateThreshold.sum_interleaved (n*n)] at h
  simpa only [value,one_mul,Nat.add_assoc] using h

end NLARootOldPoleFrobeniusMeaning
end
