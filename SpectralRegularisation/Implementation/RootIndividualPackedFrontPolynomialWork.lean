module

public import SpectralRegularisation.Implementation.RootIndividualOriginalClockDataWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference

def packedFrontConstant (q R : ℕ) : ℕ := 100000+2*NLARootOldPoleOuterLayout.paddingCost q R

/-- The exact published live frontier discards dead interpolation scratch.
Its growth is quadratic in dimension with a fixed scheme-dependent constant. -/
theorem packed_front_polynomial (q R n front : ℕ) :
    packedFrontier q R n front≤front+packedFrontConstant q R*(n+1)^2 := by
  have one : 1≤(n+1)^2:=one_le_pow₀ (by omega)
  have pad:=Nat.mul_le_mul_left (2*NLARootOldPoleOuterLayout.paddingCost q R) one
  simp only [packedFrontier,NLARootFirstIndividualUpdate.singleEnd,NLAIndividualComplexRankOneUpdateCode.endPointer,
    NLARootFirstIndividualPencil.liveEnd,NLARootFirstIndividualPencil.coefficientBase,NLARootFirstIndividualPencil.arena,
    NLAFFTClientReferenceCauchyPencilPairProgram.scratch,NLAFFTClientReferenceCauchyPencilPairProgram.coefficientBase,
    NLAReferenceCauchyPencilAugmentationData.endAddress,NLAReferenceCauchyPencilAugmentationData.rBase,
    NLAReferenceCauchyPencilAugmentationData.lBase,NLAReferenceCauchyPencilAugmentationData.kBottom,
    NLAReferenceCauchyPencilAugmentationData.kBase,packedFrontConstant]
  nlinarith only [pad]

end NLARootIndividualReference
end
