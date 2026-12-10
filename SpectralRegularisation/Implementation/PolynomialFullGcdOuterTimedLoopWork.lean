module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterTimedRoundWork

@[expose] public section

/-! The continuation premise of the opaque round theorem is discharged by
well-founded degree induction. No recursive trace remains as an input. -/
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialFullGcdOuterTimedLoop
open DeterministicSpectralRegularisation Polynomial
open NLAPolynomialHalfGcdAlgebra NLAPolynomialFullGcdStep
open NLAPolynomialFullGcdOuterInvariant NLAPolynomialFullGcdOuterControl NLAPolynomialFullGcdOuterData
open NLAPolynomialFullGcdRoundCount NLAPolynomialFullGcdOuterClockBudget
attribute [local irreducible] rootProgram address blockLengths execute DeterministicSpectralRegularisation.step

theorem loop_execution (power size cut : ℕ) (hPower : 0 < power)
    (originalF originalG f g : Polynomial ℂ) (initial : MachineState)
    (hpc : initial.pc=address power 1)
    (h : LoopInvariant originalF originalG size cut f g initial) :
    ∃ ticks final,execute (rootProgram power) ticks initial=some final ∧ final.pc=address power 6 ∧
      Finished originalF originalG size final ∧ Window initial final ∧ HighFrame initial final ∧
      (ticks:ℝ) ≤ (outerRounds f g h.nonzero h.degree_order:ℝ)*roundBudget power size := by
  apply NLAPolynomialFullGcdOuterTimedRound.round_execution power size cut hPower originalF originalG f g initial hpc h
  intro hd next nextPc nextInv
  exact loop_execution power size (halfPair f g).2.natDegree hPower originalF originalG
    (halfPair f g).2 ((halfPair f g).1%(halfPair f g).2) next nextPc nextInv
termination_by f.natDegree
decreasing_by exact continued_size_lt f g hd

end NLAPolynomialFullGcdOuterTimedLoop
end
