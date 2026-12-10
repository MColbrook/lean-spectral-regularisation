module

public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsProgramWork

@[expose] public section

/-! Exact raw physical meanings from the separately reviewed interface.
This module only names the three finite sums; it asserts no execution. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatistics
open DeterministicSpectralRegularisation NLAPolynomialDegree
open scoped BigOperators

def columnSquare (initial : MachineState) (i : Fin (initial.indices 0)) : ℝ :=
  ∑ k : Fin (initial.indices 0),Complex.normSq
    (readComplex initial.memory (initial.indices 15) (initial.indices 0*k.val+i.val))

def rowSquare (initial : MachineState) (i : Fin (initial.indices 0)) : ℝ :=
  ∑ k : Fin (initial.indices 0),Complex.normSq
    (readComplex initial.memory (initial.indices 16) (initial.indices 0*i.val+k.val))

def pairing (initial : MachineState) (i : Fin (initial.indices 0)) : ℂ :=
  ∑ k : Fin (initial.indices 0),
    readComplex initial.memory (initial.indices 16) (initial.indices 0*i.val+k.val)*
      readComplex initial.memory (initial.indices 15) (initial.indices 0*k.val+i.val)

end NLALocalIterationCandidateStatistics
end
