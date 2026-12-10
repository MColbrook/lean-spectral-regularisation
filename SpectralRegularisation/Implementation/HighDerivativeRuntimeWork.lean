module

/- The three executed linear kernels have a uniform derived linear budget.
   There is no derivative-order loop or factorial/power opcode. -/
public import SpectralRegularisation.Implementation.HighDerivativeSetupWork

@[expose] public section

namespace NLAHighDerivativeRuntime
open NLAHighDerivativeSetup

theorem clock_le_linear (m l : ℕ) : clock m l ≤ 74*(m+1)+75 := by
  unfold clock
  omega

end NLAHighDerivativeRuntime
