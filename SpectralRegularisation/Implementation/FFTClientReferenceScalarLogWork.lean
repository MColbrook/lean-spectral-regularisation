module

/- Literal logarithmic integer clocks for the actually executed quotient-FFT
scalar Cauchy numerator and evaluation. Borrowed FFT tree and multipoint
bounds are attributed to FFTClientScalarRuntimeLogBoundsWork. All natural
point counts, including zero, are retained; this is no Main claim. -/
public import SpectralRegularisation.Implementation.FFTClientScalarRuntimeLogBoundsWork
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyEvaluationRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceScalarLog
open NLAFFTClientScalarLogBounds NLAFFTClientScalarRuntimeLogBounds

def degreeWeight (n : ℕ) : ℕ := (n+2)*(logSize (n+2))^5
def numeratorConstant : ℕ := weightedConstant+51
def evaluationConstant : ℕ := weightedConstant+512*multipointConstant+200

theorem degree_le_weight (n : ℕ) : n+2 ≤ degreeWeight n := by
  have h : 1 ≤ (logSize (n+2))^5 :=
    Nat.one_le_pow 5 _ ((by decide : 1 ≤ 8).trans (logSize_ge (n+2)))
  unfold degreeWeight
  nlinarith only [h]

theorem one_le_weight (n : ℕ) : 1 ≤ degreeWeight n := by
  have h := degree_le_weight n
  omega

theorem weighted_tree_bound (radix n : ℕ) :
    NLAFFTClientPolynomialWeightedTreeExecution.treeClock radix n ≤ weightedConstant*degreeWeight n := by
  have h := weighted_bound radix n
  have hpow : (logSize (n+2))^4 ≤ (logSize (n+2))^5 :=
    Nat.pow_le_pow_right ((by decide : 1 ≤ 8).trans (logSize_ge (n+2))) (by decide)
  apply h.trans
  simpa only [degreeWeight,Nat.mul_assoc] using Nat.mul_le_mul_left (weightedConstant*(n+2)) hpow

theorem numerator_clock_bound (radix n : ℕ) :
    26*n+NLAFFTClientPolynomialWeightedTreeExecution.treeClock radix n+25 ≤
      numeratorConstant*degreeWeight n := by
  have ht := weighted_tree_bound radix n
  have hd := degree_le_weight n
  change _ ≤ (weightedConstant+51)*degreeWeight n
  nlinarith only [ht,hd,Nat.zero_le n]

theorem evaluation_multipoint_bound (radix n : ℕ) :
    NLAFFTClientPolynomialMultipointExecution.multipointClock radix
      (NLAFFTClientScalarCauchyEvaluationData.capacity n)
      (NLAFFTClientScalarCauchyEvaluationData.samples n) ≤
      (256*multipointConstant)*degreeWeight n := by
  have hpad := (padded_bounds n (n+2) (by omega)).1
  have hsize : NLAFFTClientScalarCauchyEvaluationData.capacity n+
      NLAFFTClientScalarCauchyEvaluationData.samples n+4 ≤ 8*(n+2) := by
    unfold NLAFFTClientScalarCauchyEvaluationData.capacity NLAFFTClientScalarCauchyEvaluationData.samples
    omega
  have hm := multipoint_bound radix
    (NLAFFTClientScalarCauchyEvaluationData.capacity n)
    (NLAFFTClientScalarCauchyEvaluationData.samples n)
  have hs := polylog_scaled
    (NLAFFTClientScalarCauchyEvaluationData.capacity n+
      NLAFFTClientScalarCauchyEvaluationData.samples n+4) (n+2) 5 hsize
  calc
    _ ≤ multipointConstant*((NLAFFTClientScalarCauchyEvaluationData.capacity n+
        NLAFFTClientScalarCauchyEvaluationData.samples n+4)*
      (logSize (NLAFFTClientScalarCauchyEvaluationData.capacity n+
        NLAFFTClientScalarCauchyEvaluationData.samples n+4))^5) := by
      simpa only [Nat.mul_assoc] using hm
    _ ≤ multipointConstant*((8*2^5)*(n+2)*(logSize (n+2))^5) :=
      Nat.mul_le_mul_left _ hs
    _ = (256*multipointConstant)*degreeWeight n := by
      unfold degreeWeight
      ring

theorem evaluation_clock_bound (radix n : ℕ) :
    NLAFFTClientScalarCauchyEvaluationRoot.clock radix n ≤ evaluationConstant*degreeWeight n := by
  have ht := weighted_tree_bound radix n
  have hm := evaluation_multipoint_bound radix n
  have hd := degree_le_weight n
  have hl : 66*n+138 ≤ 200*degreeWeight n := by
    nlinarith only [hd,Nat.zero_le n]
  change 26*n+NLAFFTClientPolynomialWeightedTreeExecution.treeClock radix n+25+
    2*NLAFFTClientPolynomialMultipointExecution.multipointClock radix
      (NLAFFTClientScalarCauchyEvaluationData.capacity n)
      (NLAFFTClientScalarCauchyEvaluationData.samples n)+40*(n+1)+73 ≤
      (weightedConstant+512*multipointConstant+200)*degreeWeight n
  nlinarith only [ht,hm,hl]

end NLAFFTClientReferenceScalarLog
