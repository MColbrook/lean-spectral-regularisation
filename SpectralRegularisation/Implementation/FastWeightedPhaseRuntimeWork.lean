module

public import SpectralRegularisation.Implementation.FastWeightedPhaseWordsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFastWeightedPhaseRuntime
open NLAFastWeightedPhaseProgram NLAPhaseWeightLayout NLAPolynomialClientRuntime

def circleSize (K A : ℕ) : ℕ := outputCount K A+NLAPhaseMultipointProgram.sampleCount (outputCount K A)+2

def costBound (power K A N Q m M : ℕ) : ℝ :=
  NLAPhaseWeightRuntime.clockConstant power*(padCount K A:ℝ)^exponent power+
  NLAPhaseMultipointRuntime.clockConstant power*((Nat.clog 2 (circleSize K A):ℝ)+4)^2*(circleSize K A:ℝ)^exponent power+
  NLAPolynomialMultipointRuntime.clockConstant power*((Nat.clog 2 (N+m+2):ℝ)+4)^2*(N+m+2:ℕ)^exponent power+
  NLAPolynomialMultipointRuntime.clockConstant power*((Nat.clog 2 (Q+m+2):ℝ)+4)^2*(Q+m+2:ℕ)^exponent power+
  30*(K:ℝ)+(m*(11*Nat.clog 2 (M+1)+106)+8*M:ℕ)+157

theorem wholeClock_bound (power K A N Q m M : ℕ) (hPower : 0<power) :
    (wholeClock (2^power) K A N Q m M:ℝ) ≤ costBound power K A N Q m M := by
  have hR:=NLAPhaseRadialCircleRuntime.wholeClock_bound power K A hPower
  have hT:=NLAPhaseTwinEvaluationRuntime.wholeClock_bound power N Q m M hPower
  have hc : (wholeClock (2^power) K A N Q m M:ℝ)=
      (NLAPhaseRadialCircleProgram.wholeClock (2^power) K A:ℝ)+
      (NLAPhaseTwinEvaluationProgram.wholeClock (2^power) N Q m M:ℝ)+19 := by
    simp only [wholeClock,Nat.cast_add,Nat.cast_ofNat]
  unfold costBound circleSize
  rw [hc]
  push_cast at hR hT ⊢
  linarith

end NLAFastWeightedPhaseRuntime
