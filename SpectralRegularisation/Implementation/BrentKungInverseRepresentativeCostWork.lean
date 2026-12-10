module

public import SpectralRegularisation.Implementation.BrentKungInverseRepresentativeProgramWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdMonicFastRootWork

@[expose] public section

noncomputable section
namespace NLABrentKungInverseRepresentativeCost
open NLABrentKungInverseRepresentativeProgram

/-- Every denominator-reduction instruction, including setup and its return. -/
def reductionClock (power NV e : ℕ) : ℕ :=
  (reductionAssignments power).length+1+
    NLAPolynomialRemainderNodeCalls.divisionClock (2^power) NV (e+1) e+19*e+50

/-- The peer's complete executed outer-GCD bound at the actual two counts. -/
def gcdClock (power e : ℕ) : ℝ :=
  NLAPolynomialFullGcdOuterRate.monicClockConstant power *
    ((Nat.clog 2 (2*((e+1)+e)+1) : ℝ)+1)^3 *
    ((2*((e+1)+e) : ℕ) : ℝ)^NLAPolynomialHalfGcdProductGrowth.exponent power

/-- Explicit complete clock of the fixed inverse/trace/exponential program. -/
def inverseClock (backend : NLAExternalUniformMatrixBackend.UniformBackend)
    (power NP NV e : ℕ) : ℝ :=
  (reductionClock power NV e : ℝ)+(gcdAssignments.length+1 : ℕ)+gcdClock power e+1+
    (representativeAssignments.length+1 : ℕ)+
    NLABrentKungRepresentativeExecution.representativeClock backend (2^power) NP (2*((e+1)+e)) e+1

end NLABrentKungInverseRepresentativeCost
end
