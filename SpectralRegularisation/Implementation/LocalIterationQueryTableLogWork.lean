module

/- Attributed arithmetic port of ReferenceTableLog6 and the original query
   table coarse clock. All counts/domains and actual integer clocks remain;
   logarithms stay literal and no epsilon rate is used. Zero proof credit. -/
public import SpectralRegularisation.Implementation.LocalIterationQueryScalarLogWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryTableProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLALocalIterationQueryTableLog
open NLAFFTClientReferenceScalarLog NLALocalIterationQueryScalarLog

def tableConstant : ℕ := entryConstant+queryConstant+128

theorem coarse_table_clock (radix n k count queries : ℕ) (hc : count≤n+1) :
    NLAFFTClientReferenceCauchyQueryTableProgram.clock radix n k count queries≤
      (k+1)^2*(NLAFFTClientReferenceCauchyQueryScalarEntry.clock radix n count+
        NLAFFTClientScalarCauchyQueryRoot.clock radix n count+128*(n+2)) := by
  unfold NLAFFTClientReferenceCauchyQueryTableProgram.clock
  nlinarith [Nat.zero_le (k*k*NLAFFTClientScalarCauchyQueryRoot.clock radix n count),
    Nat.zero_le (k*NLAFFTClientScalarCauchyQueryRoot.clock radix n count),
    Nat.zero_le (k*NLAFFTClientReferenceCauchyQueryScalarEntry.clock radix n count),
    Nat.zero_le (k*k*n),Nat.zero_le (k*n)]

theorem table_clock_bound (radix n k count queries : ℕ) (hc : count≤n+1) :
    NLAFFTClientReferenceCauchyQueryTableProgram.clock radix n k count queries≤
      tableConstant*(k+1)^2*degreeWeight n := by
  have he:=entry_clock_bound radix n count hc
  have hs:=query_clock_bound radix n count hc
  have hd:=degree_le_weight n
  have hsum : NLAFFTClientReferenceCauchyQueryScalarEntry.clock radix n count+
      NLAFFTClientScalarCauchyQueryRoot.clock radix n count+128*(n+2)≤tableConstant*degreeWeight n := by
    unfold tableConstant
    nlinarith only [he,hs,hd]
  calc
    _≤(k+1)^2*(NLAFFTClientReferenceCauchyQueryScalarEntry.clock radix n count+
        NLAFFTClientScalarCauchyQueryRoot.clock radix n count+128*(n+2)) :=
      coarse_table_clock radix n k count queries hc
    _≤(k+1)^2*(tableConstant*degreeWeight n) := Nat.mul_le_mul_left _ hsum
    _=tableConstant*(k+1)^2*degreeWeight n := by ring

theorem one_le_factor_weight (n k : ℕ) : 1≤(k+1)^2*degreeWeight n := by
  have hk : 1≤(k+1)^2:=Nat.one_le_pow 2 _ (by omega)
  simpa only [Nat.one_mul] using Nat.mul_le_mul hk (one_le_weight n)

theorem tableConstant_positive : 0<tableConstant := by unfold tableConstant;omega

end NLALocalIterationQueryTableLog
