module

public import SpectralRegularisation.Implementation.LocalIterationCauchyPointProgramWork

@[expose] public section

/-! A physical layout change only: no matrix value, derivative or trace
certificate is an input. Arbitrary counts, independent ranks and zero
dimensions are retained. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyPointData
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALocalIterationCauchyPointProgram

def queries (t : MachineState) : ℕ := t.indices 0
def leftRank (t : MachineState) : ℕ := t.indices 1
def rightRank (t : MachineState) : ℕ := t.indices 2
def frontier (t : MachineState) : ℕ := t.indices 31

structure SourcesBefore (t : MachineState) : Prop where
  values : t.indices 15+2*entries (rightRank t) (leftRank t)*queries t ≤ frontier t
  derivatives : t.indices 16+2*entries (rightRank t) (leftRank t)*queries t ≤ frontier t

structure Result (initial final : MachineState) : Prop where
  query_count : final.indices 0=queries initial
  left_rank : final.indices 1=leftRank initial
  right_rank : final.indices 2=rightRank initial
  value_pointer : final.indices 15=valueBase (queries initial) (frontier initial)
  derivative_pointer : final.indices 16=derivativeBase (queries initial) (rightRank initial)
    (leftRank initial) (frontier initial)
  final_frontier : final.indices 17=finalEnd (queries initial) (rightRank initial)
    (leftRank initial) (frontier initial)
  arena : final.indices 31=finalEnd (queries initial) (rightRank initial)
    (leftRank initial) (frontier initial)
  values : ∀ j<queries initial,∀ e<entries (rightRank initial) (leftRank initial),
    readComplex final.memory (final.indices 15) (entries (rightRank initial) (leftRank initial)*j+e)=
      readComplex initial.memory (initial.indices 15) (queries initial*e+j)
  derivatives : ∀ j<queries initial,∀ e<entries (rightRank initial) (leftRank initial),
    readComplex final.memory (final.indices 16) (entries (rightRank initial) (leftRank initial)*j+e)=
      readComplex initial.memory (initial.indices 16) (queries initial*e+j)
  memory : ∀ x,x<frontier initial ∨ finalEnd (queries initial) (rightRank initial)
    (leftRank initial) (frontier initial) ≤ x → final.memory x=initial.memory x
  indices : ∀ i,42110 ≤ i → (i<113100 ∨ 113200 ≤ i) → final.indices i=initial.indices i
  registers : ∀ i,32 ≤ i → final.registers i=initial.registers i

end NLALocalIterationCauchyPointData
end

