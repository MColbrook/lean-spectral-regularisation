module

public import SpectralRegularisation.Implementation.LocalIterationScalarCauchyJetProgramWork
public import SpectralRegularisation.Implementation.FFTClientReferenceScalarLogWork

@[expose] public section

/-! Literal logarithmic bound for the fixed nineteen-stage scalar Cauchy
jet clock. This arithmetic wrapper does not supply the still separate
whole-consumer execution proof. Counts0 and repeated inputs remain valid. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationScalarCauchyJetLog
open NLALocalIterationScalarCauchyJetProgram
  NLAFFTClientScalarLogBounds NLAFFTClientScalarRuntimeLogBounds

def rateConstant : ℕ := weightedConstant+
  512*NLALocalIterationPolynomialJetLog.rateConstant+158

theorem capacity_size_bound (n m : ℕ) : capacity n+m+4 ≤ 8*(n+m+4) := by
  have h:=(padded_bounds n (n+m+4) (by omega)).1
  unfold capacity
  omega

theorem clock_bound (n m : ℕ) :
    clock n m ≤ rateConstant*(n+m+4)*(logSize (n+m+4))^5 := by
  let S:=n+m+4
  have hW:=NLAFFTClientReferenceScalarLog.weighted_tree_bound 32 n
  have hWM:=polylog_mono (n+2) S 5 (by dsimp [S];omega)
  have hWS : NLAFFTClientPolynomialWeightedTreeExecution.treeClock 32 n ≤
      weightedConstant*((n+2)*(logSize (n+2))^5) := by
    simpa only [NLAFFTClientReferenceScalarLog.degreeWeight,Nat.mul_assoc] using hW
  have hWeighted : NLAFFTClientPolynomialWeightedTreeExecution.treeClock 32 n ≤
      weightedConstant*(S*(logSize S)^5):=hWS.trans (Nat.mul_le_mul_left _ hWM)
  have hJ:=NLALocalIterationPolynomialJetLog.clock_bound (capacity n) m
  have hScaled:=polylog_scaled (capacity n+m+4) S 5 (capacity_size_bound n m)
  have hJet : NLALocalIterationPolynomialJetProgram.clock (capacity n) m ≤
      (256*NLALocalIterationPolynomialJetLog.rateConstant)*S*(logSize S)^5 := by
    calc
      _ ≤ NLALocalIterationPolynomialJetLog.rateConstant*
          ((capacity n+m+4)*(logSize (capacity n+m+4))^5) := by
        simpa only [Nat.mul_assoc] using hJ
      _ ≤ NLALocalIterationPolynomialJetLog.rateConstant*((8*2^5)*S*(logSize S)^5) :=
        Nat.mul_le_mul_left _ hScaled
      _ = _ := by
        change NLALocalIterationPolynomialJetLog.rateConstant*(256*S*(logSize S)^5)=_
        ring
  have hSize : S ≤ S*(logSize S)^5:=NLALocalIterationPolynomialJetLog.size_le_weight n m
  have hLinear : 26*n+158*m+237 ≤ 158*S:=by dsimp [S];omega
  unfold clock rateConstant
  change _ ≤ (weightedConstant+512*NLALocalIterationPolynomialJetLog.rateConstant+158)*S*(logSize S)^5
  nlinarith only [hWeighted,hJet,hLinear,hSize]

end NLALocalIterationScalarCauchyJetLog
end
