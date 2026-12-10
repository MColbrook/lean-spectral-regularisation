module

public import SpectralRegularisation.Implementation.BatchedCoreArbitraryOrderBoundsWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreArbitraryClockEnvelope
open NLABatchedCoreTwoProductData NLABatchedCoreArbitraryOrderSelection
open NLABatchedCoreArbitraryOrderData NLABatchedCoreArbitraryOrderBounds
open NLABatchedCoreArbitraryScale NLABatchedCoreStoppedCappedRate NLABatchedCoreStoppedClosedRate

def sourceEnvelope (L : Layout) : ℝ := logCube L.halfPrecision*(L.halfPrecision:ℝ)*
  (max (max 1 L.alpha) L.beta:ℝ)*
    ((L.halfPrecision:ℝ)^(1/16:ℝ)+(max 1 L.alpha:ℝ)^(19/50:ℝ))

def extraClock (L : Layout) : ℕ :=
  3*depth L+(L.alpha+L.beta)*(8*precision L+12*L.halfPrecision+41)+
    L.beta*(28*L.outputCount+8*gap L (precision L)+82)+371

theorem core_envelope (L : Layout) (hn : 0<L.halfPrecision) (ha : L.alpha ≤ 16*L.halfPrecision) :
    targetEnvelope (core L (precision L)) ≤ 16384*sourceEnvelope L := by
  have h:=envelope_bound L.halfPrecision (precision L) (max 1 L.alpha) L.beta (order_linear L hn ha)
  convert h using 1 <;>
    dsimp only [targetEnvelope,closedEnvelope,NLABatchedCoreStoppedRateEnvelope.width,
      NLABatchedCoreStoppedRateEnvelope.channelCap,NLABatchedCoreStoppedRateEnvelope.powerFactor,
      sourceEnvelope,logCube,core,NLABatchedCoreStoppedAllocationData.allocated,padded] <;>
    norm_num <;> ring

theorem extra_clock_nat (L : Layout) (hn : 0<L.halfPrecision)
    (ha : L.alpha ≤ 16*L.halfPrecision) (hp : L.outputCount ≤ 16*L.halfPrecision) :
    extraClock L ≤ 2000*L.halfPrecision*max (max 1 L.alpha) L.beta := by
  let B:=max (max 1 L.alpha) L.beta
  have hN:=order_linear L hn ha
  have hd:=(order_bounds L).2.2.2.2
  have hg : gap L (precision L) ≤ precision L := Nat.sub_le _ _
  have hA : L.alpha ≤ B := (Nat.le_max_right 1 L.alpha).trans (Nat.le_max_left _ _)
  have hB : L.beta ≤ B := Nat.le_max_right _ _
  have h1 : 1 ≤ B := (Nat.le_max_left 1 L.alpha).trans (Nat.le_max_left _ _)
  have hSum : L.alpha+L.beta ≤ 2*B := by omega
  have hMult : 8*precision L+12*L.halfPrecision+41 ≤ 309*L.halfPrecision := by omega
  have hMult' : 28*L.outputCount+8*gap L (precision L)+82 ≤ 786*L.halfPrecision := by omega
  have hT:=Nat.mul_le_mul hSum hMult
  have hU:=Nat.mul_le_mul hB hMult'
  have hMass : L.halfPrecision ≤ L.halfPrecision*B := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left L.halfPrecision h1
  have hMass1 : 1 ≤ L.halfPrecision*B := by nlinarith only [hMass,hn]
  change extraClock L ≤ 2000*L.halfPrecision*B
  dsimp only [extraClock]
  nlinarith only [hT,hU,hN,hd,hMass,hMass1]

theorem envelope_ge (L : Layout) (hn : 0<L.halfPrecision) :
    (L.halfPrecision:ℝ)*(max (max 1 L.alpha) L.beta:ℝ) ≤ sourceEnvelope L := by
  have hn' : (1:ℝ) ≤ L.halfPrecision := by exact_mod_cast hn
  have hF : 1 ≤ logCube L.halfPrecision := by
    have h0 : (0:ℝ) ≤ Nat.clog 2 (L.halfPrecision+2) := Nat.cast_nonneg _
    dsimp only [logCube]
    calc
      (1:ℝ)=1^3 := by norm_num
      _ ≤ ((Nat.clog 2 (L.halfPrecision+2):ℝ)+8)^3 := by gcongr;linarith
  have hZ : 1 ≤ (L.halfPrecision:ℝ)^(1/16:ℝ)+(max 1 L.alpha:ℝ)^(19/50:ℝ) := by
    have hp:=Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ (1/16:ℝ))
    have h0 : (0:ℝ) ≤ (max 1 L.alpha:ℝ)^(19/50:ℝ) := by positivity
    linarith only [hp,h0]
  calc
    _ = 1*(L.halfPrecision:ℝ)*(max (max 1 L.alpha) L.beta:ℝ)*1 := by ring
    _ ≤ _ := by dsimp only [sourceEnvelope];gcongr

theorem extra_clock_bound (L : Layout) (hn : 0<L.halfPrecision)
    (ha : L.alpha ≤ 16*L.halfPrecision) (hp : L.outputCount ≤ 16*L.halfPrecision) :
    (extraClock L:ℝ) ≤ 2000*sourceEnvelope L := by
  have hNat:=extra_clock_nat L hn ha hp
  have hReal : (extraClock L:ℝ) ≤ 2000*(L.halfPrecision:ℝ)*(max (max 1 L.alpha) L.beta:ℝ) :=
    by exact_mod_cast hNat
  nlinarith only [hReal,envelope_ge L hn]

end NLABatchedCoreArbitraryClockEnvelope
