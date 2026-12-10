module

public import SpectralRegularisation.Implementation.LocalIterationCauchyMatrixProgramWork

@[expose] public section

/-! Literal logarithmic rate for the actual nested-loop clock. Independent
ranks and zero counts are retained; no epsilon absorption is performed. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyMatrixRuntime
open NLAFFTClientScalarLogBounds

def rateConstant : ℕ := NLALocalIterationCauchyEntryBounds.rateConstant+8

theorem rateConstant_pos : 0<rateConstant := by
  unfold rateConstant
  omega

theorem entry_clock_bound (n m : ℕ) :
    NLALocalIterationCauchyEntryProgram.clock n m+8 ≤
      rateConstant*(n+m+4)*(logSize (n+m+4))^5 := by
  have hE:=NLALocalIterationCauchyEntryBounds.clock_bound n m
  have hSize:=NLALocalIterationPolynomialJetLog.size_le_weight n m
  have hWeight : 1 ≤ (n+m+4)*(logSize (n+m+4))^5:=by omega
  have hEight : 8 ≤ 8*((n+m+4)*(logSize (n+m+4))^5):=by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 8 hWeight
  calc
    _ ≤ NLALocalIterationCauchyEntryBounds.rateConstant*(n+m+4)*(logSize (n+m+4))^5+
        8*((n+m+4)*(logSize (n+m+4))^5):=Nat.add_le_add hE hEight
    _ = _:=by unfold rateConstant;ring

theorem clock_bound (n r s m : ℕ) :
    NLALocalIterationCauchyMatrixProgram.clock n r s m ≤
      rateConstant*r*s*(n+m+4)*(logSize (n+m+4))^5+6*s+37 := by
  have h:=Nat.mul_le_mul_left (r*s) (entry_clock_bound n m)
  calc
    _ ≤ r*s*(rateConstant*(n+m+4)*(logSize (n+m+4))^5)+6*s+37:=
      Nat.add_le_add_right (Nat.add_le_add_right h (6*s)) 37
    _ = _:=by ring

end NLALocalIterationCauchyMatrixRuntime
end

