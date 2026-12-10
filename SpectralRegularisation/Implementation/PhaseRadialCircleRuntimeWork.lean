module

public import SpectralRegularisation.Implementation.PhaseRadialCircleWordsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseRadialCircleRuntime
open NLAPhaseRadialCircleProgram NLAPhaseWeightLayout NLAPolynomialClientRuntime

theorem wholeClock_bound (power K A : ℕ) (hPower : 0<power) :
    (wholeClock (2^power) K A:ℝ) ≤ 30*(K:ℝ)+53+
      NLAPhaseWeightRuntime.clockConstant power*(padCount K A:ℝ)^exponent power+
      NLAPhaseMultipointRuntime.clockConstant power*
        ((Nat.clog 2 (outputCount K A+NLAPhaseMultipointProgram.sampleCount (outputCount K A)+2):ℝ)+4)^2*
        (outputCount K A+NLAPhaseMultipointProgram.sampleCount (outputCount K A)+2:ℕ)^exponent power := by
  have hw:=NLAPhaseWeightedCircleRuntime.wholeClock_bound power K A hPower
  have hc : (wholeClock (2^power) K A:ℝ)=30*(K:ℝ)+50+
      (NLAPhaseWeightedCircleProgram.wholeClock (2^power) K A:ℝ) := by
    simp only [wholeClock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [hc]
  linarith

end NLAPhaseRadialCircleRuntime
