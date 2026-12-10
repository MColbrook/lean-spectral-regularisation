module

public import SpectralRegularisation.Implementation.FFTClientCauchyScalarClockBoundsWork
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorRuntimeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.Pairing
open NLAFFTClientCauchyScalarClockBounds NLAFFTClientScalarLogBounds

def scalarQueryConstant : ℕ := 3*scalarConstant+200

/-- The counted denominator and numerator calls are charged once per
physical query table. All n targets and independent zero ranks remain. -/
theorem scalar_query_clock_bound (radix n : ℕ) (n1 : 1≤n) :
    NLAFFTClientScalarCauchyQueryRoot.clock radix n n≤scalarQueryConstant*degreeFactor n := by
  have padded:=NLAFFTClientPolynomialMultipoint.paddedCount_upper n
  have maxEq:max 1 n=n:=max_eq_right n1
  change 2^Nat.clog 2 n<2*max 1 n at padded
  rw [maxEq] at padded
  have capacity:NLAFFTClientScalarCauchyQueryData.capacity n≤2*n:=by
    unfold NLAFFTClientScalarCauchyQueryData.capacity
    omega
  have weighted:=weighted_row radix n
  change NLAFFTClientPolynomialWeightedTreeExecution.treeClock radix n+12*n+25≤scalarConstant*degreeFactor n at weighted
  have evaluation:=evaluation_row radix n (NLAFFTClientScalarCauchyQueryData.capacity n) capacity
  change NLAFFTClientPolynomialMultipointExecution.multipointClock radix
    (NLAFFTClientScalarCauchyQueryData.capacity n) n+12*n+26≤scalarConstant*degreeFactor n at evaluation
  have size:=factor_ge n
  have pos:=factor_pos n
  unfold NLAFFTClientScalarCauchyQueryRoot.clock scalarQueryConstant
  nlinarith only [weighted,evaluation,size,pos]

theorem scalar_query_table_clock_bound (radix n k ptr : ℕ) (n1 : 1≤n) :
    NLAFFTClientReferenceCauchyQueryTableProgram.clock radix n k n ptr≤
      (scalarQueryConstant+400)*(k+1)^2*degreeFactor n := by
  let V:=degreeFactor n
  have size:n≤V:=(Nat.le_add_right n 2).trans (factor_ge n)
  have positive:1≤V:=by have:=factor_pos n;omega
  have root:=scalar_query_clock_bound radix n n1
  have pre:NLAFFTClientScalarCauchyQueryRoot.clock radix n n+12*n+91≤(scalarQueryConstant+103)*V:=by
    change _≤scalarQueryConstant*V at root
    nlinarith only [root,size,positive]
  have body:NLAFFTClientReferenceCauchyQueryScalarEntry.clock radix n n+3≤(scalarQueryConstant+294)*V:=by
    unfold NLAFFTClientReferenceCauchyQueryScalarEntry.clock
    change _≤scalarQueryConstant*V at root
    nlinarith only [root,size,positive]
  have amplified:=Nat.mul_le_mul_left (k*k) body
  have kpos:=Nat.mul_le_mul_left k positive
  unfold NLAFFTClientReferenceCauchyQueryTableProgram.clock
  change _≤(scalarQueryConstant+400)*(k+1)^2*V
  nlinarith only [pre,amplified,kpos,positive,Nat.zero_le (scalarQueryConstant*k*V),Nat.zero_le (k^2*V)]
#print axioms scalar_query_clock_bound
#print axioms scalar_query_table_clock_bound
end NLARootBatch.Pairing
end
