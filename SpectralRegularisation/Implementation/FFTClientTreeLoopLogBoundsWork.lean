module

/- Bounds for the actual row clocks in the product, weighted-product, and
   remainder trees.  The equal-mass identities are reused from the pinned
   polynomial-tree developments; the logarithmic estimates are new. -/
public import SpectralRegularisation.Implementation.FFTClientScalarLogBoundsWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointClockWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialWeightedTreeExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientTreeLoopLogBounds
open NLAFFTClientScalarLogBounds NLAPolynomialProductTreeLayout

def productLevelConstant : ℕ := 8*NLAQuotientProductWrapperRuntime.clockConstant+55
def remainderLevelConstant : ℕ := pairConstant+63
def weightedLevelConstant : ℕ := 16*NLAQuotientProductWrapperRuntime.clockConstant+200

theorem product_body (k K h : ℕ) (hh : h < K) :
    NLAFFTClientPolynomialProductTreeRootBody.bodyClock k K h ≤
      productLevelConstant*(2^K)*(logSize (2^K))^3 := by
  let A := nodeCount K (h+1)
  let R := 2^h
  let L := 2^K
  have hA : 0 < A := by dsimp only [A,nodeCount]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hm : A*R ≤ L := by
    change 2^(K-(h+1))*2^h ≤ 2^K
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ha : A ≤ L := by nlinarith only [hm,hR]
  have hr : R ≤ L := by nlinarith only [hm,hA]
  have hp : 1 ≤ (logSize L)^3 := by
    simpa only [one_pow] using Nat.pow_le_pow_left ((by decide : 1 ≤ 8).trans (logSize_ge L)) 3
  have hn : L ≤ L*(logSize L)^3 := by nlinarith only [hp]
  have hroot := product_weighted k A R (R+1) L hR hm hr (by omega)
  change 3*A+A*(NLAQuotientProductClientBackend.rootClock k (R+1)+12)+40 ≤ _
  change _ ≤ productLevelConstant*L*(logSize L)^3
  unfold productLevelConstant
  nlinarith only [hroot,ha,hL,hn]

theorem product_loop (k K remaining h : ℕ) (hc : h+remaining=K) :
    NLAFFTClientPolynomialProductTreeRootLoop.loopClock k K h remaining ≤
      remaining*(productLevelConstant*(2^K)*(logSize (2^K))^3+2)+1 := by
  induction remaining generalizing h with
  | zero => simp [NLAFFTClientPolynomialProductTreeRootLoop.loopClock]
  | succ remaining ih =>
    have hb := product_body k K h (by omega)
    have ht := ih (h+1) (by omega)
    simp only [NLAFFTClientPolynomialProductTreeRootLoop.loopClock]
    nlinarith only [hb,ht]

theorem remainder_body (k K a : ℕ) (ha : a < K) :
    NLAFFTClientPolynomialMultipointBody.bodyClock k K a ≤
      remainderLevelConstant*(2^K)*(logSize (2^K))^4 := by
  let A := 2^a
  let R := NLAFFTClientPolynomialMultipointLayout.width K (a+1)
  let L := 2^K
  have hA : 0 < A := by dsimp only [A]; positivity
  have hR : 0 < R := by dsimp only [R,NLAFFTClientPolynomialMultipointLayout.width]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hm : A*R ≤ L := by
    change 2^a*2^(K-(a+1)) ≤ 2^K
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hAsize : A ≤ L := by nlinarith only [hm,hR]
  have hRsize : R ≤ L := by nlinarith only [hm,hA]
  have hp : 1 ≤ (logSize L)^4 := by
    simpa only [one_pow] using Nat.pow_le_pow_left ((by decide : 1 ≤ 8).trans (logSize_ge L)) 4
  have hn : L ≤ L*(logSize L)^4 := by nlinarith only [hp]
  have hpair := pair_weighted k A R L hR hm hRsize
  change 3*R+A*(NLAFFTClientPolynomialRemainderPairTree.pairClock k R+13)+47 ≤ _
  change _ ≤ remainderLevelConstant*L*(logSize L)^4
  unfold remainderLevelConstant
  nlinarith only [hpair,hAsize,hRsize,hL,hn]

theorem remainder_loop (k K remaining a : ℕ) (hc : a+remaining=K) :
    NLAFFTClientPolynomialMultipointLoop.loopClock k K a remaining ≤
      remaining*(remainderLevelConstant*(2^K)*(logSize (2^K))^4+2)+1 := by
  induction remaining generalizing a with
  | zero => simp [NLAFFTClientPolynomialMultipointLoop.loopClock]
  | succ remaining ih =>
    have hb := remainder_body k K a (by omega)
    have ht := ih (a+1) (by omega)
    simp only [NLAFFTClientPolynomialMultipointLoop.loopClock]
    nlinarith only [hb,ht]

theorem weighted_body (k K h : ℕ) (hh : h < K) :
    NLAFFTClientPolynomialWeightedTreeBody.bodyClock k K h ≤
      weightedLevelConstant*(2^K)*(logSize (2^K))^3 := by
  let A := nodeCount K (h+1)
  let R := 2^h
  let L := 2^K
  have hA : 0 < A := by dsimp only [A,nodeCount]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hm : A*R ≤ L := by
    change 2^(K-(h+1))*2^h ≤ 2^K
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ha : A ≤ L := by nlinarith only [hm,hR]
  have hr : R ≤ L := by nlinarith only [hm,hA]
  have hp : 1 ≤ (logSize L)^3 := by
    simpa only [one_pow] using Nat.pow_le_pow_left ((by decide : 1 ≤ 8).trans (logSize_ge L)) 3
  have hn : L ≤ L*(logSize L)^3 := by nlinarith only [hp]
  have hroot := product_weighted k A R (R+1) L hR hm hr (by omega)
  have hsub : 2*(R+1)-1 = 2*R+1 := by omega
  change 3*A+A*(NLAFFTClientPolynomialInterpolationLevelProgram.rowClock k (R+1)+13)+47 ≤ _
  rw [NLAFFTClientPolynomialInterpolationLevelProgram.rowClock,hsub]
  change _ ≤ weightedLevelConstant*L*(logSize L)^3
  unfold weightedLevelConstant
  nlinarith only [hroot,ha,hm,hL,hn]

theorem weighted_loop (k K remaining h : ℕ) (hc : h+remaining=K) :
    NLAFFTClientPolynomialWeightedTreeLoop.loopClock k K h remaining ≤
      remaining*(weightedLevelConstant*(2^K)*(logSize (2^K))^3+2)+1 := by
  induction remaining generalizing h with
  | zero => simp [NLAFFTClientPolynomialWeightedTreeLoop.loopClock]
  | succ remaining ih =>
    have hb := weighted_body k K h (by omega)
    have ht := ih (h+1) (by omega)
    simp only [NLAFFTClientPolynomialWeightedTreeLoop.loopClock]
    nlinarith only [hb,ht]

end NLAFFTClientTreeLoopLogBounds
