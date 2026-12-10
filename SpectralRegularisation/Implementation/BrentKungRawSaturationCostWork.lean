module

public import SpectralRegularisation.Implementation.BrentKungRawSaturationCallerWork
public import SpectralRegularisation.Implementation.PolynomialClientRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawSaturationCost
open NLABrentKungRawSaturationProgram NLABrentKungRawSaturationDivisionSetup

def saturationClock (power NW NV d dg : ℕ) : ℝ :=
  quotientClock power NW NV d dg+
    (30*NLAPolynomialRemainderNodeCalls.workCapacity (d+1) dg+
      (normalizationAssignments power).length+finishAssignments.length+21 : ℕ)

/-- Nonmonic division includes an extra actual normalization prefix. Its
linear overhead is bounded explicitly against the frozen monic clock. -/
theorem divisionClock_le_uniform (power N Uq d U : ℕ) (hk : 2 ≤ 2^power)
    (hN : N ≤ U) (hQ : Uq ≤ U) (hDegree : d+1 ≤ Uq) :
    NLABrentKungRawSaturationDivisionCall.divisionClock power N Uq d ≤
      NLAPolynomialRemainderUniformClock.uniformDivisionClock (2^power) U+200*U := by
  have hOld:=NLAPolynomialRemainderUniformClock.divisionClock_le_uniform
    (2^power) N Uq d U hk hN hQ hDegree
  have hU : 1 ≤ U := by omega
  have hP : NLAPolynomialRemainderNodeCalls.workCapacity N d ≤ 2*U :=
    (NLAPolynomialRemainderNodeBounds.workCapacity_upper N d).le.trans
      (Nat.mul_le_mul_left 2 (max_le hU (max_le (hDegree.trans hQ) ((Nat.sub_le N d).trans hN))))
  dsimp only [NLABrentKungRawSaturationDivisionCall.divisionClock,
    NLAPolynomialRemainderNodeCalls.divisionClock] at *
  omega

theorem saturationClock_expansion (power NW NV d dg : ℕ) :
    saturationClock power NW NV d dg=
      (NLABrentKungRawPowerRuntime.rawClock (2^power) NW NV d : ℝ)+
      NLABrentKungInverseRepresentativeCost.gcdClock power d+
      (NLABrentKungRawSaturationDivisionCall.divisionClock power (d+1) (dg+1) dg : ℝ)+
      30*(NLAPolynomialRemainderNodeCalls.workCapacity (d+1) dg : ℝ)+68 := by
  simp only [saturationClock,quotientClock,prefixClock,powerAssignments,gcdAssignments,
    divisionAssignments,normalizationAssignments,finishAssignments,List.length_cons,List.length_nil,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

end NLABrentKungRawSaturationCost
end
