module

public import SpectralRegularisation.Implementation.RootBatchScalarQueryClockBoundWork
public import SpectralRegularisation.Implementation.RootBatchActualFastCofactorProducerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace NLARootBatch.Pairing
open NLAFFTClientCauchyScalarClockBounds

theorem rectangular_cofactor_product_clock (side : Bool) (n r l : ℕ) :
    NLAGeneralRectangularProductProgram.clock
      (NLAFFTClientResolventQueryProductProgram.productRows side n r)
      (NLAFFTClientResolventQueryProductProgram.productCols side n r) l≤
      100*(n+1)*(r+1)*(l+1) := by
  cases side <;>unfold NLAFFTClientResolventQueryProductProgram.productRows
    NLAFFTClientResolventQueryProductProgram.productCols NLAGeneralRectangularProductProgram.clock
  all_goals simp only [Bool.false_eq_true,ite_false,ite_true];ring_nf;omega

theorem cofactor_identity_clock (n r : ℕ) :
    NLAFFTClientBatchIdentityMinusProgram.clock n r≤100*(n+1)*(r+1)^2 := by
  unfold NLAFFTClientBatchIdentityMinusProgram.clock
  ring_nf
  omega

/-- The actual arbitrary-query cofactor calls retain their explicit fifth
power in the small rank and one ambient-dimension polylogarithmic factor.
The query pointer is preserved as an arbitrary argument of the program. -/
theorem cofactor_clock_polynomial (side : Bool) (radix n r l W ptr : ℕ)
    (n1 : 1≤n) (rW : r≤W) (lW : l≤W) :
    NLAFFTClientResolventQueryCofactorProgram.clock side radix n r l n ptr≤
      (scalarQueryConstant+6000)*degreeFactor n*(W+1)^5 := by
  let V:=degreeFactor n
  have nV:n≤V:=(Nat.le_add_right n 2).trans (factor_ge n)
  have oneV:1≤V:=by have:=factor_pos n;omega
  have size:n+1≤2*V:=by omega
  have product:=rectangular_cofactor_product_clock side n r l
  have productB:NLAGeneralRectangularProductProgram.clock
      (NLAFFTClientResolventQueryProductProgram.productRows side n r)
      (NLAFFTClientResolventQueryProductProgram.productCols side n r) l≤200*V*(W+1)^2:=by
    apply product.trans
    calc _≤100*(2*V)*(W+1)*(W+1):=by gcongr
         _=_:=by ring
  have table:=scalar_query_table_clock_bound radix n r ptr n1
  have tableB:NLAFFTClientReferenceCauchyQueryTableProgram.clock radix n r n ptr≤
      (scalarQueryConstant+400)*V*(W+1)^2:=by
    apply table.trans
    change (scalarQueryConstant+400)*(r+1)^2*V≤_
    calc _≤(scalarQueryConstant+400)*(W+1)^2*V:=by gcongr
         _=_:=by ring
  have identity:=cofactor_identity_clock n r
  have identityB:NLAFFTClientBatchIdentityMinusProgram.clock n r≤200*V*(W+1)^2:=by
    apply identity.trans
    calc _≤100*(2*V)*(W+1)^2:=by gcongr
         _=_:=by ring
  have selected:2200*(n+1)*(r+1)^5≤4400*V*(W+1)^5:=by
    calc _≤2200*(2*V)*(W+1)^5:=by gcongr
         _=_:=by ring
  have nr:r*n≤W*V:=Nat.mul_le_mul rW nV
  have rv:r≤W*V:=(rW.trans (by nlinarith only [oneV]))
  have transpose:21*(n*r+r+1)≤63*V*(W+1)^2:=by
    nlinarith only [nr,rv,oneV,Nat.zero_le (V*W^2)]
  have power:(W+1)^2≤(W+1)^5:=Nat.pow_le_pow_right (by omega) (by decide)
  have product5:200*V*(W+1)^2≤200*V*(W+1)^5:=by gcongr
  have table5:(scalarQueryConstant+400)*V*(W+1)^2≤(scalarQueryConstant+400)*V*(W+1)^5:=by gcongr
  have transpose5:63*V*(W+1)^2≤63*V*(W+1)^5:=by gcongr
  have unit:1≤V*(W+1)^5:=Nat.succ_le_of_lt (by positivity)
  have original:=NLAFFTClientResolventQueryCofactorRuntime.clock_bound side radix n r l n ptr
  unfold NLAFFTClientResolventQuerySmallProgram.clock NLAFFTClientResolventQueryProductProgram.clock at original
  change _≤(scalarQueryConstant+6000)*V*(W+1)^5
  nlinarith only [original,productB,tableB,identityB,selected,transpose,
    product5,table5,transpose5,unit]

theorem actual_fast_cofactor_clock_bound (n r l W ptr : ℕ) (n1 : 1≤n) (rW : r≤W) (lW : l≤W) :
    fastCofactorClock n r l ptr≤(2*scalarQueryConstant+13000)*degreeFactor n*(W+1)^5 := by
  have right:=cofactor_clock_polynomial true 32 n r l W ptr n1 rW lW
  have left:=cofactor_clock_polynomial false 32 n l r W ptr n1 lW rW
  let V:=degreeFactor n
  have nV:n≤V:=(Nat.le_add_right n 2).trans (factor_ge n)
  have oneV:1≤V:=by have:=factor_pos n;omega
  have adjoint:NLALocalIterationLowAdjointProgram.clock n l≤124*V*(W+1)^5:=by
    unfold NLALocalIterationLowAdjointProgram.clock NLALocalIterationLowAdjointProgram.bodyBound
    have base:65*n+52≤117*V:=by omega
    have growth:W≤(W+1)^5:=by
      have one:1≤W+1:=by omega
      have h:=Nat.pow_le_pow_right one (by decide : 1≤5)
      simp only [pow_one] at h
      exact (Nat.le_succ W).trans h
    have first:=Nat.mul_le_mul lW base
    have second:=Nat.mul_le_mul_left (117*V) growth
    have unit:1≤V*(W+1)^5:=Nat.succ_le_of_lt (by positivity)
    nlinarith only [first,second,unit]
  have unit:1≤V*(W+1)^5:=Nat.succ_le_of_lt (by positivity)
  unfold fastCofactorClock
  change _≤(2*scalarQueryConstant+13000)*V*(W+1)^5
  nlinarith only [right,left,adjoint,unit]
#print axioms rectangular_cofactor_product_clock
#print axioms cofactor_identity_clock
#print axioms cofactor_clock_polynomial
#print axioms actual_fast_cofactor_clock_bound
end NLARootBatch.Pairing
end
