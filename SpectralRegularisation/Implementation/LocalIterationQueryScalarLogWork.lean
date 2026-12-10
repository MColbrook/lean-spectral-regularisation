module

/- Literal logarithmic clocks for the actual arbitrary-query FFT consumer.
   Arithmetic and polynomial runtime bounds are attributed to ReferenceScalarLog6
   and ScalarRuntimeLogBounds. Zero repeated proof credit; no epsilon absorption.
   Counts include zero and the original rate premise count<=n+1 remains explicit. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceScalarLogWork
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyQueryRootWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryScalarEntryRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLALocalIterationQueryScalarLog
open NLAFFTClientScalarLogBounds NLAFFTClientScalarRuntimeLogBounds
open NLAFFTClientReferenceScalarLog

def queryConstant : ℕ := weightedConstant+512*multipointConstant+200
def entryConstant : ℕ := queryConstant+512

theorem query_multipoint_bound (radix n count : ℕ) (hc : count≤n+1) :
    NLAFFTClientPolynomialMultipointExecution.multipointClock radix
      (NLAFFTClientScalarCauchyQueryData.capacity n) count≤
      (256*multipointConstant)*degreeWeight n := by
  have hpad:=(padded_bounds n (n+2) (by omega)).1
  have hsize : NLAFFTClientScalarCauchyQueryData.capacity n+count+4≤8*(n+2) := by
    unfold NLAFFTClientScalarCauchyQueryData.capacity
    omega
  have hm:=multipoint_bound radix (NLAFFTClientScalarCauchyQueryData.capacity n) count
  have hs:=polylog_scaled (NLAFFTClientScalarCauchyQueryData.capacity n+count+4) (n+2) 5 hsize
  calc
    _≤multipointConstant*((NLAFFTClientScalarCauchyQueryData.capacity n+count+4)*
        (logSize (NLAFFTClientScalarCauchyQueryData.capacity n+count+4))^5) := by
      simpa only [Nat.mul_assoc] using hm
    _≤multipointConstant*((8*2^5)*(n+2)*(logSize (n+2))^5) := Nat.mul_le_mul_left _ hs
    _=(256*multipointConstant)*degreeWeight n := by unfold degreeWeight;ring

theorem query_clock_bound (radix n count : ℕ) (hc : count≤n+1) :
    NLAFFTClientScalarCauchyQueryRoot.clock radix n count≤queryConstant*degreeWeight n := by
  have ht:=weighted_tree_bound radix n
  have hm:=query_multipoint_bound radix n count hc
  have hd:=degree_le_weight n
  have hlinear : 26*n+31*count+105≤200*degreeWeight n := by
    nlinarith only [hd,hc,Nat.zero_le n]
  change 26*n+NLAFFTClientPolynomialWeightedTreeExecution.treeClock radix n+25+
    2*NLAFFTClientPolynomialMultipointExecution.multipointClock radix
      (NLAFFTClientScalarCauchyQueryData.capacity n) count+31*count+80≤
    (weightedConstant+512*multipointConstant+200)*degreeWeight n
  nlinarith only [ht,hm,hlinear]

theorem queryConstant_positive : 0<queryConstant := by unfold queryConstant;omega

theorem entry_clock_split (radix n count : ℕ) :
    NLAFFTClientReferenceCauchyQueryScalarEntry.clock radix n count=
      NLAFFTClientScalarCauchyQueryRoot.clock radix n count+40*n+66*count+185 := rfl

theorem entry_clock_bound (radix n count : ℕ) (hc : count≤n+1) :
    NLAFFTClientReferenceCauchyQueryScalarEntry.clock radix n count≤entryConstant*degreeWeight n := by
  have hs:=query_clock_bound radix n count hc
  have hd:=degree_le_weight n
  rw [entry_clock_split]
  change _≤(queryConstant+512)*degreeWeight n
  nlinarith only [hs,hd,hc,Nat.zero_le n]

theorem entryConstant_positive : 0<entryConstant := by unfold entryConstant;omega

end NLALocalIterationQueryScalarLog
