module

public import SpectralRegularisation.Implementation.RootBatchPairFromGenuineSourceWork
public import SpectralRegularisation.Implementation.RootBatchScalarQueryClockBoundWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
namespace NLARootBatch.Pairing
open NLAFFTClientCauchyScalarClockBounds NLAFFTClientScalarLogBounds

/-- The genuine derivative, contraction, and two word reorders are
bounded at independent current ranks, on the same n original targets. -/
theorem jet_pairing_clock_bound (n r l W : ℕ) (n1 : 1≤n) (rW : r≤W) (lW : l≤W) :
    jetTariff n r l+n*queryTariff r l+21*(n*r+r+1)+21*(r*n+n+1)+78≤
      (256*NLALocalIterationCauchyMatrixRuntime.rateConstant+1000)*degreeFactor n*(W+1)^2 := by
  let V:=degreeFactor n
  let B:=V*(W+1)^2
  have nV:n≤V:=(Nat.le_add_right n 2).trans (factor_ge n)
  have oneV:1≤V:=by have:=factor_pos n;omega
  have power:W+1≤(W+1)^2:=by nlinarith
  have powB:(W+1)^2≤B:=by
    simpa only [one_mul] using Nat.mul_le_mul_right ((W+1)^2) oneV
  have rB:r≤B:=(rW.trans (Nat.le_succ W)).trans (power.trans powB)
  have lB:l≤B:=(lW.trans (Nat.le_succ W)).trans (power.trans powB)
  have unit:1≤(W+1)^2:=Nat.succ_le_of_lt (by positivity)
  have nB:n≤B:=nV.trans (by simpa only [mul_one] using Nat.mul_le_mul_left V unit)
  have oneB:1≤B:=n1.trans nB
  have prod:r*l≤(W+1)^2:=by
    simpa only [pow_two] using Nat.mul_le_mul (rW.trans (Nat.le_succ W)) (lW.trans (Nat.le_succ W))
  have nrl:n*(r*l)≤B:=Nat.mul_le_mul nV prod
  have nr:n*r≤B:=by
    exact Nat.mul_le_mul nV ((rW.trans (Nat.le_succ W)).trans power)
  have nl:n*l≤B:=by
    exact Nat.mul_le_mul nV ((lW.trans (Nat.le_succ W)).trans power)
  have scale:=scaled_polylog NLALocalIterationCauchyMatrixRuntime.rateConstant (n+n+4) (n+2) (by omega)
  change NLALocalIterationCauchyMatrixRuntime.rateConstant*(n+n+4)*(logSize (n+n+4))^5≤
    (256*NLALocalIterationCauchyMatrixRuntime.rateConstant)*V at scale
  have main:NLALocalIterationCauchyMatrixRuntime.rateConstant*r*l*(n+n+4)*(logSize (n+n+4))^5≤
      256*NLALocalIterationCauchyMatrixRuntime.rateConstant*B:=by
    calc
      _ = r*l*(NLALocalIterationCauchyMatrixRuntime.rateConstant*(n+n+4)*(logSize (n+n+4))^5):=by ring
      _ ≤ r*l*((256*NLALocalIterationCauchyMatrixRuntime.rateConstant)*V):=Nat.mul_le_mul_left (r*l) scale
      _ ≤ (W+1)^2*((256*NLALocalIterationCauchyMatrixRuntime.rateConstant)*V):=
        Nat.mul_le_mul_right _ prod
      _ = _:=by dsimp [B];ring
  unfold jetTariff queryTariff
  conv_rhs => rw [Nat.mul_assoc]
  change _≤(256*NLALocalIterationCauchyMatrixRuntime.rateConstant+1000)*B
  generalize constantEq : NLALocalIterationCauchyMatrixRuntime.rateConstant=C at main ⊢
  nlinarith only [main,nrl,nr,nl,nB,rB,lB,oneB]
#print axioms jet_pairing_clock_bound
end NLARootBatch.Pairing
end
