module

public import SpectralRegularisation.Implementation.LocalIterationQueryTableLogWork
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairRuntimeWork

@[expose] public section

/-! Bound both selected cofactor evaluations by the degree-logarithm
weight and the fifth power of the common rank. Reuse the actual fixed FFT
query table proof and the counted rectangular and cofactor kernels. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open NLAFFTClientReferenceScalarLog NLALocalIterationQueryTableLog NLAFFTClientResolventQueryProductProgram

theorem small_clock_cap (side : Bool) (n r s k query : ℕ) (hr : r≤k) (hs : s≤k) :
    NLAFFTClientResolventQuerySmallProgram.clock side 32 n r s n query ≤
      200*(n+1)*(k+1)^2+tableConstant*(k+1)^2*degreeWeight n := by
  have product : NLAGeneralRectangularProductProgram.clock (productRows side n r) (productCols side n r) s ≤
      60*(n+1)*(k+1)^2 := by
    cases side
    · calc
        _ ≤ 19+n*(k*(18*k+24)+8) := by
          simp only [productRows,productCols,Bool.false_eq_true,ite_false,NLAGeneralRectangularProductProgram.clock]
          gcongr
        _ ≤ _ := by nlinarith
    · calc
        _ ≤ 19+k*(n*(18*k+24)+8) := by
          simp only [productRows,productCols,ite_true,NLAGeneralRectangularProductProgram.clock]
          gcongr
        _ ≤ _ := by nlinarith
  have idc : NLAFFTClientBatchIdentityMinusProgram.clock n r ≤ 100*(n+1)*(k+1)^2 := by
    apply (NLAFFTClientBatchIdentityMinusProgram.clock_bound n r).trans
    gcongr
  have tab : NLAFFTClientReferenceCauchyQueryTableProgram.clock 32 n r n query ≤
      tableConstant*(k+1)^2*degreeWeight n := by
    apply (table_clock_bound _ _ _ _ _ (by omega)).trans
    gcongr
  unfold NLAFFTClientResolventQuerySmallProgram.clock NLAFFTClientResolventQueryProductProgram.clock
  nlinarith only [product,idc,tab,Nat.zero_le (n*k),Nat.zero_le (n*k*k),Nat.zero_le k,Nat.zero_le n]

theorem cofactor_pair_cap (n r s k query : ℕ) (hr : r≤k) (hs : s≤k) (hk : k≤n) :
    NLAFFTClientResolventCofactorPairProgram.clock 32 n r s n query ≤
      1000*(n+1)^2+5000*(n+1)*(k+1)^5+2*tableConstant*(k+1)^2*degreeWeight n := by
  have a:=small_clock_cap true n r s k query hr hs
  have b:=small_clock_cap false n s r k query hs hr
  have c:=NLAFFTClientResolventCofactorPairRuntime.clock_bound 32 n r s n query
  have quad : 80*(n+s+1)^2 ≤ 80*(n+n+1)^2 := by gcongr;omega
  have fr : 2200*(n+1)*(r+1)^5 ≤ 2200*(n+1)*(k+1)^5 := by gcongr
  have fs : 2200*(n+1)*(s+1)^5 ≤ 2200*(n+1)*(k+1)^5 := by gcongr
  have rr : 21*(n*r+r+1) ≤ 21*(n*k+k+1) := by gcongr
  have ss : 21*(n*s+s+1) ≤ 21*(n*k+k+1) := by gcongr
  have hscale : (n+1)*(k+1)^2 ≤ (n+1)*(k+1)^5 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hrow : n*k+k+1 ≤ (n+1)*(k+1)^2 := by
    nlinarith [Nat.zero_le (n*k*k),Nat.zero_le (k*k)]
  have hz : 0≤(n+1)*(k+1)^5 := Nat.zero_le _
  nlinarith only [a,b,c,quad,fr,fs,rr,ss,hrow,hscale,hz,Nat.zero_le n,Nat.zero_le (n*n)]

end NLARootGeneralGenerator
end
