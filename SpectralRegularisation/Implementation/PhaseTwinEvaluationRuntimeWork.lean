module

public import SpectralRegularisation.Implementation.PhaseTwinEvaluationExecutionWork
public import SpectralRegularisation.Implementation.PolynomialMultipointRuntimeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseTwinEvaluationRuntime
open NLAPhaseTwinEvaluationProgram NLAPolynomialClientRuntime

theorem wholeClock_exact (k N Q m M : ℕ) : wholeClock k N Q m M=
    NLAPolynomialMultipointExecution.multipointClock k N m+
      NLAPolynomialMultipointExecution.multipointClock k Q m+
      m*(11*Nat.clog 2 (M+1)+106)+8*M+85 := by
  unfold wholeClock NLAPhaseOffsetTrialProgram.evaluatedClock
    NLAPhaseFlagTrial.selectClock NLAPhaseFlagExecution.phaseClock
  ring

theorem wholeClock_bound (power N Q m M : ℕ) (hPower : 0<power) :
    (wholeClock (2^power) N Q m M:ℝ) ≤
      NLAPolynomialMultipointRuntime.clockConstant power*
        ((Nat.clog 2 (N+m+2):ℝ)+4)^2*(N+m+2:ℕ)^exponent power+
      NLAPolynomialMultipointRuntime.clockConstant power*
        ((Nat.clog 2 (Q+m+2):ℝ)+4)^2*(Q+m+2:ℕ)^exponent power+
      (m*(11*Nat.clog 2 (M+1)+106)+8*M+85:ℕ) := by
  have hp:=NLAPolynomialMultipointRuntime.multipointClock_bound power N m hPower
  have hq:=NLAPolynomialMultipointRuntime.multipointClock_bound power Q m hPower
  have hc : (wholeClock (2^power) N Q m M:ℝ)=
      (NLAPolynomialMultipointExecution.multipointClock (2^power) N m:ℝ)+
      (NLAPolynomialMultipointExecution.multipointClock (2^power) Q m:ℝ)+
      (m*(11*Nat.clog 2 (M+1)+106)+8*M+85:ℕ) := by
    rw [wholeClock_exact]
    simp only [Nat.cast_add]
    ring
  rw [hc]
  linarith

end NLAPhaseTwinEvaluationRuntime
