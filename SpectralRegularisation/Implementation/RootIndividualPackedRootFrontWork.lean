module

public import SpectralRegularisation.Implementation.RootIndividualPackedFrontPolynomialWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference

def compactedRootFrontConstant (q R : ℕ) : ℕ := 14000+packedFrontConstant q R

theorem paired_front_le_packed (q R n front : ℕ) :
    NLARootFirstIndividualUpdate.singleEnd q R n
      (NLARootFirstIndividualUpdate.singleEnd q R n (NLARootFirstIndividualPencil.liveEnd n front))+
      2*n+2*n+4≤packedFrontier q R n front := by
  simp only [packedFrontier,NLARootFirstIndividualUpdate.singleEnd,NLAIndividualComplexRankOneUpdateCode.endPointer,
    NLARootFirstIndividualPencil.liveEnd,NLARootFirstIndividualPencil.coefficientBase,NLARootFirstIndividualPencil.arena,
    NLAFFTClientReferenceCauchyPencilPairProgram.scratch,NLAFFTClientReferenceCauchyPencilPairProgram.coefficientBase,
    NLAReferenceCauchyPencilAugmentationData.endAddress,NLAReferenceCauchyPencilAugmentationData.rBase,
    NLAReferenceCauchyPencilAugmentationData.lBase,NLAReferenceCauchyPencilAugmentationData.kBottom,
    NLAReferenceCauchyPencilAugmentationData.kBase]
  omega

/-- Combine the actual direction allocation with the pair/normalization
frontier, retaining a fixed coefficient independent of dimension and level. -/
theorem compacted_root_front {n L front rootFront : ℕ} (q R : ℕ) (hL : 1≤L)
    (cap : front≤14000*(n+1)^2*L)
    (actual : rootFront=NLARootFirstIndividualUpdate.singleEnd q R n
      (NLARootFirstIndividualUpdate.singleEnd q R n (NLARootFirstIndividualPencil.liveEnd n front))+
      2*n+2*n+4) :
    rootFront≤compactedRootFrontConstant q R*(n+1)^2*L^8 := by
  have leq : rootFront≤front+packedFrontConstant q R*(n+1)^2:=by
    rw [actual]
    exact (paired_front_le_packed q R n front).trans (packed_front_polynomial q R n front)
  have lp : L≤L^8:=by simpa only [pow_one] using Nat.pow_le_pow_right hL (by decide : 1≤8)
  have first:=cap.trans (Nat.mul_le_mul_left (14000*(n+1)^2) lp)
  have last:=Nat.le_mul_of_pos_right (packedFrontConstant q R*(n+1)^2)
    (show 1≤L^8 from one_le_pow₀ hL)
  calc
    _≤14000*(n+1)^2*L^8+(packedFrontConstant q R*(n+1)^2)*L^8:=
      leq.trans (Nat.add_le_add first last)
    _=_:=by unfold compactedRootFrontConstant;ring

end NLARootIndividualReference
end
