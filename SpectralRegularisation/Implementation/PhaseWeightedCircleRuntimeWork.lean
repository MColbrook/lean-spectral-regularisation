module

public import SpectralRegularisation.Implementation.PhaseWeightedCircleWordsWork
public import SpectralRegularisation.Implementation.PhaseWeightRuntimeWork
public import SpectralRegularisation.Implementation.PhaseMultipointRuntimeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightedCircleRuntime
open NLAPhaseWeightedCircleProgram NLAPhaseWeightLayout NLAPolynomialClientRuntime

theorem wholeClock_bound (power K A : ℕ) (hPower : 0<power) :
    (wholeClock (2^power) K A:ℝ) ≤
      NLAPhaseWeightRuntime.clockConstant power*(padCount K A:ℝ)^exponent power+
      NLAPhaseMultipointRuntime.clockConstant power*
        ((Nat.clog 2 (outputCount K A+NLAPhaseMultipointProgram.sampleCount (outputCount K A)+2):ℝ)+4)^2*
        (outputCount K A+NLAPhaseMultipointProgram.sampleCount (outputCount K A)+2:ℕ)^exponent power+3 := by
  have hw:=NLAPhaseWeightRuntime.weightClock_bound power K A hPower
  have hm:=NLAPhaseMultipointRuntime.phaseClock_bound power (outputCount K A) hPower
  have hc : (wholeClock (2^power) K A:ℝ)=
      (NLAPhaseWeightExecution.weightClock (2^power) K A:ℝ)+3+
      (NLAPhaseMultipointExecution.phaseClock (2^power) (outputCount K A):ℝ) := by
    simp only [wholeClock,Nat.cast_add,Nat.cast_ofNat]
  rw [hc]
  linarith

end NLAPhaseWeightedCircleRuntime
