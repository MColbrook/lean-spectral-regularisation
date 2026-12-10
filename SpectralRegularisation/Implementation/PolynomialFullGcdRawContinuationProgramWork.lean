module

public import SpectralRegularisation.Implementation.PolynomialFullGcdHalfRoundFastWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdNonbaseExecutionWork

@[expose] public section

/-! This fixed code computes a half-round and its nonbase continuation.
The surrounding outer loop must branch on the computed second count before
calling the nonbase continuation; its semantic endpoint keeps that branch guard. -/
noncomputable section
namespace NLAPolynomialFullGcdRawContinuationProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def capAssignments : List Assignment := [.add 14000 2000 2001]

def continuedProgram (power : ℕ) : Program := NLAPolynomialFirstReturn.sequence
  (program capAssignments) (NLAPolynomialFirstReturn.sequence
    (NLAPolynomialFullGcdHalfRoundProgram.halfRoundProgram power)
    (NLAPolynomialFullGcdNonbaseProgram.nonbaseProgram (2^power)))

end NLAPolynomialFullGcdRawContinuationProgram
end
