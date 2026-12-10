module

public import SpectralRegularisation.Implementation.RootTerminalStaticFactorsWork
public import SpectralRegularisation.Implementation.RootIndividualPackedFrontPolynomialWork
public import SpectralRegularisation.Implementation.RootTerminalPricedBodyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalClock
open NLARootLocalStagePotential NLARootTerminalContinuation NLARootIndividualReference
  NLARootGeneralGenerator NLARootTerminalExecution NLARootTerminalCompact NLALocalIterationCandidateStatisticsData

theorem terminal_scan_front (n L : ℕ) (level : 1≤L) :
    scanFrontCap n L (compactEnd n)≤3000*(n+1)^2*L := by
  have area : (n+1)^2≤(n+1)^2*L:=Nat.le_mul_of_pos_right _ level
  have n2 : n^2≤(n+1)^2*L:=(show n^2≤(n+1)^2 by exact Nat.pow_le_pow_left (Nat.le_succ n) 2).trans area
  have nn : n≤(n+1)^2*L:=(show n≤(n+1)^2 by nlinarith).trans area
  have nl:=Nat.mul_le_mul_right L (show n≤(n+1)^2 by nlinarith)
  have one : 1≤(n+1)^2*L:=(show 1≤(n+1)^2 by nlinarith).trans area
  unfold scanFrontCap scanDepthCap finalEnd pairingBase betaBase alphaBase transposeBase compactEnd squareWords vectorWords
  nlinarith only [n2,nn,nl,one]

theorem terminal_extra_round (n L : ℕ) (level : 1≤L) :
    extraRoundCost n L≤3100000*(n+1)^2*L := by
  have area : (n+1)^2≤(n+1)^2*L:=Nat.le_mul_of_pos_right _ level
  have n2 : n^2≤(n+1)^2*L:=(show n^2≤(n+1)^2 by exact Nat.pow_le_pow_left (Nat.le_succ n) 2).trans area
  have lin : n+1≤(n+1)^2*L:=(show n+1≤(n+1)^2 by nlinarith).trans area
  have nl:=Nat.mul_le_mul_right L (show (n+1)*n≤(n+1)^2 by nlinarith)
  unfold extraRoundCost scanCostCap scanDepthCap compactEnd squareWords vectorWords
  nlinarith only [area,n2,lin,nl]

theorem terminal_direction_end (n f : ℕ) : directionEnd n f≤f+11000*(n+1)^2 := by
  unfold directionEnd NLAIndividualPhysicalSigns.arenaLength NLAIndividualPhysicalSigns.virtualWeights
    NLAIndividualPhysicalSigns.virtualRight NLAIndividualPhysicalSigns.virtualLeft
  nlinarith

def terminalFrontConstant (q R : ℕ) := 14000+packedFrontConstant q R

theorem terminal_advance_front (q R n L f : ℕ) (lv : 1≤L) (cap : f≤scanFrontCap n L (compactEnd n)) :
    advanceFront q R n f≤terminalFrontConstant q R*(n+1)^2*L^8 := by
  have compare : advanceFront q R n f≤packedFrontier q R n (directionEnd n f):=by
    simp only [advanceFront,packedFrontier,NLARootFirstIndividualUpdate.singleEnd,NLAIndividualComplexRankOneUpdateCode.endPointer,
      NLARootFirstIndividualPencil.liveEnd,NLARootFirstIndividualPencil.coefficientBase,NLARootFirstIndividualPencil.arena,
      NLAFFTClientReferenceCauchyPencilPairProgram.scratch,NLAFFTClientReferenceCauchyPencilPairProgram.coefficientBase,
      NLAReferenceCauchyPencilAugmentationData.endAddress,NLAReferenceCauchyPencilAugmentationData.rBase,
      NLAReferenceCauchyPencilAugmentationData.lBase,NLAReferenceCauchyPencilAugmentationData.kBottom,
      NLAReferenceCauchyPencilAugmentationData.kBase]
    nlinarith
  have packed:=compare.trans (packed_front_polynomial q R n (directionEnd n f))
  have raw:=terminal_direction_end n f
  have scan:=cap.trans (terminal_scan_front n L lv)
  have inc := Nat.le_mul_of_pos_right ((11000+packedFrontConstant q R)*(n+1)^2) lv
  have l8 : L≤L^8:=by simpa only [pow_one] using Nat.pow_le_pow_right lv (by decide : 1≤8)
  apply le_trans _ (Nat.mul_le_mul_left (terminalFrontConstant q R*(n+1)^2) l8)
  unfold terminalFrontConstant
  nlinarith only [packed,raw,scan,inc]

#print axioms terminal_scan_front
#print axioms terminal_extra_round
#print axioms terminal_direction_end
#print axioms terminal_advance_front
end NLARootTerminalClock
end
