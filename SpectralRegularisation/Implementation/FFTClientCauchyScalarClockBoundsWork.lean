module

/- Scalar preparation and output costs of the actual quotient-FFT Whole
   Cauchy program. Every coefficient-count factor remains linear. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseTailDataWork
public import SpectralRegularisation.Implementation.FFTClientScalarRuntimeLogBoundsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientCauchyScalarClockBounds
open NLAFFTClientScalarLogBounds NLAFFTClientScalarRuntimeLogBounds
open NLAFFTClientCauchyDenseCanonicalData NLAFFTClientCauchyDensePreparationData
open NLAFFTClientCauchyDenseProgram
open NLAFFTClientCauchyDenseTailData

def degreeFactor (n : ℕ) : ℕ := (n+2)*(logSize (n+2))^5
def scalarConstant : ℕ :=
  256*(interpolationConstant+weightedConstant+multipointConstant+treeConstant)+1000
def wholeConstant : ℕ := 6*scalarConstant+2001

theorem scaled_polylog (C a n : ℕ) (ha : a≤8*n) :
    C*a*(logSize a)^5 ≤ (256*C)*(n*(logSize n)^5) := by
  have h := polylog_scaled a n 5 ha
  calc
    _ = C*(a*(logSize a)^5) := by ring
    _ ≤ C*((8*2^5)*n*(logSize n)^5) := Nat.mul_le_mul_left C h
    _ = _ := by ring

theorem factor_ge (n : ℕ) : n+2 ≤ degreeFactor n := by
  have h := Nat.pow_le_pow_left ((by decide : 1≤8).trans (logSize_ge (n+2))) 5
  simp only [one_pow] at h
  unfold degreeFactor
  nlinarith only [h]

theorem factor_pos (n : ℕ) : 0 < degreeFactor n := by have h := factor_ge n; omega

theorem interpolation_row (K n : ℕ) :
    NLAFFTClientBatchedNodeInterpolationExecution.rowClock K n ≤ scalarConstant*degreeFactor n := by
  have h := interpolation_bound K n
  have hs := polylog_scaled (n+4) (n+2) 5 (by omega)
  have hm : NLAFFTClientPolynomialInterpolationExecution.interpolationClock K n ≤
      (256*interpolationConstant)*degreeFactor n := by
    apply h.trans
    exact scaled_polylog interpolationConstant (n+4) (n+2) (by omega)
  have hn := factor_ge n
  have hv := factor_pos n
  have hl : 12*n+25 ≤ 37*degreeFactor n := by omega
  have hc : 256*interpolationConstant+37 ≤ scalarConstant := by unfold scalarConstant; omega
  unfold NLAFFTClientBatchedNodeInterpolationExecution.rowClock
  exact (show NLAFFTClientPolynomialInterpolationExecution.interpolationClock K n+12*n+25 ≤
      (256*interpolationConstant+37)*degreeFactor n by nlinarith only [hm,hl]).trans
    (Nat.mul_le_mul_right _ hc)

theorem weighted_row (K n : ℕ) :
    NLAFFTClientBatchedNodeWeightedExecution.rowClock K n ≤ scalarConstant*degreeFactor n := by
  have h := weighted_bound K n
  have hp := Nat.pow_le_pow_right ((by decide : 1≤8).trans (logSize_ge (n+2))) (by decide : 4≤5)
  have hm : NLAFFTClientPolynomialWeightedTreeExecution.treeClock K n ≤
      weightedConstant*degreeFactor n := by
    apply h.trans
    simpa only [degreeFactor,Nat.mul_assoc] using Nat.mul_le_mul_left (weightedConstant*(n+2)) hp
  have hn := factor_ge n
  have hv := factor_pos n
  have hl : 12*n+25 ≤ 37*degreeFactor n := by omega
  have hc : weightedConstant+37 ≤ scalarConstant := by unfold scalarConstant; omega
  unfold NLAFFTClientBatchedNodeWeightedExecution.rowClock
  exact (show NLAFFTClientPolynomialWeightedTreeExecution.treeClock K n+12*n+25 ≤
      (weightedConstant+37)*degreeFactor n by nlinarith only [hm,hl]).trans
    (Nat.mul_le_mul_right _ hc)

theorem node_product (K n : ℕ) :
    NLAFFTClientCauchyNodeProductExecution.nodeClock K n ≤ scalarConstant*degreeFactor n := by
  have h := tree_bound K n
  have hp := Nat.pow_le_pow_right ((by decide : 1≤8).trans (logSize_ge (n+2))) (by decide : 4≤5)
  have hm : NLAFFTClientPolynomialProductTreeRootExecution.treeClock K n ≤ treeConstant*degreeFactor n := by
    apply h.trans
    simpa only [degreeFactor,Nat.mul_assoc] using Nat.mul_le_mul_left (treeConstant*(n+2)) hp
  have hn := factor_ge n
  have hv := factor_pos n
  have hl : 12*(n+1)+25 ≤ 37*degreeFactor n := by omega
  have hc : treeConstant+37 ≤ scalarConstant := by unfold scalarConstant; omega
  unfold NLAFFTClientCauchyNodeProductExecution.nodeClock
  exact (show NLAFFTClientPolynomialProductTreeRootExecution.treeClock K n+12*(n+1)+25 ≤
      (treeConstant+37)*degreeFactor n by nlinarith only [hm,hl]).trans (Nat.mul_le_mul_right _ hc)

theorem evaluation_row (K n count : ℕ) (hc : count≤2*n) :
    NLAFFTClientBatchedNodeEvaluationExecution.rowClock K count n ≤ scalarConstant*degreeFactor n := by
  have h := multipoint_bound K count n
  have hs := polylog_scaled (count+n+4) (n+2) 5 (by omega)
  have hm : NLAFFTClientPolynomialMultipointExecution.multipointClock K count n ≤
      (256*multipointConstant)*degreeFactor n := by
    apply h.trans
    exact scaled_polylog multipointConstant (count+n+4) (n+2) (by omega)
  have hn := factor_ge n
  have hv := factor_pos n
  have hl : 12*n+26 ≤ 38*degreeFactor n := by omega
  have hC : 256*multipointConstant+38 ≤ scalarConstant := by unfold scalarConstant; omega
  unfold NLAFFTClientBatchedNodeEvaluationExecution.rowClock
  exact (show NLAFFTClientPolynomialMultipointExecution.multipointClock K count n+12*n+26 ≤
      (256*multipointConstant+38)*degreeFactor n by nlinarith only [hm,hl]).trans
    (Nat.mul_le_mul_right _ hC)

theorem linear_rows_bound (A B C D n rows V : ℕ) (hn : n≤V) (hV : 1≤V) :
    rows*(A*n+B)+C*n+D ≤ (A+B+C+D)*(rows+1)*V := by
  have hrow := Nat.mul_le_mul_left rows hn
  have hrows := Nat.mul_le_mul_left rows hV
  have hA := Nat.mul_le_mul_left A hrow
  have hB := Nat.mul_le_mul_left B hrows
  have hC := Nat.mul_le_mul_left C hn
  have hD := Nat.mul_le_mul_left D hV
  nlinarith only [hA,hB,hC,hD,Nat.zero_le (C*rows*V),Nat.zero_le (D*rows*V),
    Nat.zero_le (A*V),Nat.zero_le (B*V)]

theorem batch_bound (C a b rows V clock : ℕ) (hv : 1≤V) (hc : clock≤C*V) :
    rows*(clock+a)+b ≤ (C+a+b)*(rows+1)*V := by
  calc
    _ ≤ rows*(C*V+a)+b := by gcongr
    _ ≤ _ := by simpa only [Nat.zero_mul,Nat.add_zero] using
      linear_rows_bound C a 0 b V rows V (le_refl _) hv

theorem transpose_forward (n rows : ℕ) :
    NLAOrdinaryRectangularTransposeProgram.transposeClock n rows ≤ 48*(rows+1)*degreeFactor n := by
  have hn := factor_ge n
  have hv := factor_pos n
  simpa only [NLAOrdinaryRectangularTransposeProgram.transposeClock,Nat.zero_mul,Nat.add_zero] using
    linear_rows_bound 11 21 0 16 n rows (degreeFactor n) (by omega) (by omega)

theorem transpose_reverse (n rows : ℕ) :
    NLAOrdinaryRectangularTransposeProgram.transposeClock rows n ≤ 48*(rows+1)*degreeFactor n := by
  have hn := factor_ge n
  have hv := factor_pos n
  have h := linear_rows_bound 11 0 21 16 n rows (degreeFactor n) (by omega) (by omega)
  simpa only [NLAOrdinaryRectangularTransposeProgram.transposeClock] using
    (show n*(11*rows+21)+16 ≤ 48*(rows+1)*degreeFactor n by nlinarith only [h])

theorem preparation_bound (K n w r : ℕ) :
    preparationClock K n w r ≤ (4*scalarConstant+1000)*(w+r+1)*degreeFactor n := by
  let V := degreeFactor n
  have hv : 1≤V := by have h := factor_pos n; omega
  have hiw := batch_bound scalarConstant 12 20 w V _ hv (interpolation_row K n)
  have hww := batch_bound scalarConstant 12 20 w V _ hv (weighted_row K n)
  have hir := batch_bound scalarConstant 12 20 r V _ hv (interpolation_row K n)
  have htw := transpose_forward n w
  have htr := transpose_forward n r
  have hq := node_product K n
  have hmW : w+1≤w+r+1 := by omega
  have hmR : r+1≤w+r+1 := by omega
  have hIW := (Nat.mul_le_mul_left (scalarConstant+32) (Nat.mul_le_mul_right V hmW))
  have hIR := (Nat.mul_le_mul_left (scalarConstant+32) (Nat.mul_le_mul_right V hmR))
  have hTW := (Nat.mul_le_mul_left 48 (Nat.mul_le_mul_right V hmW))
  have hTR := (Nat.mul_le_mul_left 48 (Nat.mul_le_mul_right V hmR))
  have hmass : V≤(w+r+1)*V := by nlinarith only [Nat.zero_le (w*V),Nat.zero_le (r*V)]
  have hQ := Nat.mul_le_mul_left scalarConstant hmass
  have h79 := Nat.mul_le_mul_left 79 (hv.trans hmass)
  dsimp only [preparationClock,NLAFFTClientBatchedNodeInterpolationLoop.batchClock,
    NLAFFTClientBatchedNodeWeightedLoop.batchClock]
  change _ ≤ (4*scalarConstant+1000)*(w+r+1)*V
  nlinarith only [hiw,hww,hir,htw,htr,hq,hIW,hIR,hTW,hTR,hQ,h79]

theorem tail_bound (K q R n w r base : ℕ) (hn : 0<n) :
    tailClock K q R n w r base ≤
      NLAFFTClientBatchedGeneralQRemainderExecution.remainderClock K q R (remainderLayout n w r base)+
        (2*scalarConstant+1000)*(r+1)*degreeFactor n := by
  let V := degreeFactor n
  let S := NLAFFTClientBatchedGeneralQRemainderData.count (remainderLayout n w r base)
  have hS : S≤2*n := by dsimp only [S,NLAFFTClientBatchedGeneralQRemainderData.count,remainderLayout]; omega
  have hv : 1≤V := by have h := factor_pos n; omega
  have hnV : n≤V := by have h := factor_ge n; omega
  have he := batch_bound scalarConstant 13 23 r V _ hv (evaluation_row K n S hS)
  have hd := evaluation_row K n (n+1) (by omega)
  have ht := transpose_reverse n r
  have hq := linear_rows_bound 31 20 0 20 n r V hnV hv
  have hlinear : 12*r*S ≤ 24*(r+1)*V := by
    have h := Nat.mul_le_mul_left r (hS.trans (Nat.mul_le_mul_left 2 hnV))
    nlinarith only [h,Nat.zero_le V]
  have hmass : V≤(r+1)*V := by nlinarith only [Nat.zero_le (r*V)]
  have hD := Nat.mul_le_mul_left scalarConstant hmass
  have h60 := Nat.mul_le_mul_left 60 (hv.trans hmass)
  dsimp only [tailClock]
  change 60+NLAFFTClientBatchedGeneralQRemainderExecution.remainderClock K q R (remainderLayout n w r base)+
    12*r*S+NLAFFTClientBatchedNodeEvaluationBatchLoop.batchClock K r S n+
    NLAFFTClientBatchedNodeEvaluationExecution.rowClock K (n+1) n+
    NLACauchyQuotientBatchClock.batchClock r n+
    NLAOrdinaryRectangularTransposeProgram.transposeClock r n ≤ _
  dsimp only [NLAFFTClientBatchedNodeEvaluationBatchLoop.batchClock,NLACauchyQuotientBatchClock.batchClock]
  change _ ≤ NLAFFTClientBatchedGeneralQRemainderExecution.remainderClock K q R (remainderLayout n w r base)+
    (2*scalarConstant+1000)*(r+1)*V
  nlinarith only [he,hd,ht,hq,hlinear,hD,h60]

theorem whole_overhead (K q R n w r base : ℕ) (hn : 0<n) :
    wholeClock K q R n w r base ≤
      NLAFFTClientBatchedGeneralQRemainderExecution.remainderClock K q R (remainderLayout n w r base)+
        wholeConstant*(w+r+1)*degreeFactor n := by
  have hp := preparation_bound K n w r
  have ht := tail_bound K q R n w r base hn
  have hm : (r+1)*degreeFactor n ≤ (w+r+1)*degreeFactor n := by gcongr <;> omega
  have ht' := Nat.mul_le_mul_left (2*scalarConstant+1000) hm
  have h1 : 1≤(w+r+1)*degreeFactor n := by
    have hv := factor_pos n
    nlinarith only [hv,Nat.zero_le (w*degreeFactor n),Nat.zero_le (r*degreeFactor n)]
  dsimp only [wholeClock,wholeConstant]
  nlinarith only [hp,ht,ht',h1]

end NLAFFTClientCauchyScalarClockBounds
