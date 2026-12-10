module

public import SpectralRegularisation.Implementation.LocalIterationCauchyWeightsProgramWork
public import SpectralRegularisation.Implementation.LocalIterationScalarCauchyJetDataWork

@[expose] public section

/-! Actual raw storage contract. Rectangular ranks r and s are independent;
all zero dimensions are included. No norm, Gram, rank-equality, matrix
value, allocation, future trace or cost oracle is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyWeightsData
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALocalIterationCauchyWeightsProgram
open scoped ComplexConjugate

def order (t : MachineState) : ℕ := t.indices 0
def rightRank (t : MachineState) : ℕ := t.indices 1
def leftRank (t : MachineState) : ℕ := t.indices 2
def queries (t : MachineState) : ℕ := t.indices 19
def frontier (t : MachineState) : ℕ := t.indices 31
def rightSource (t : MachineState) : ℕ := t.indices 16
def leftSource (t : MachineState) : ℕ := t.indices 17

structure SourcesBefore (t : MachineState) : Prop where
  poles : t.indices 15+2*order t  ≤  frontier t
  right : rightSource t+2*order t*rightRank t  ≤  frontier t
  left : leftSource t+2*order t*leftRank t  ≤  frontier t
  query : t.indices 18+2*queries t  ≤  frontier t

structure Result (initial final : MachineState) : Prop where
  count : final.indices 0=order initial
  right_rank : final.indices 1=rightRank initial
  left_rank : final.indices 2=leftRank initial
  pole_source : final.indices 15=initial.indices 15
  right_source : final.indices 16=rightBase (order initial) (rightRank initial)
    (leftRank initial) (leftSource initial) (frontier initial)
  left_source : final.indices 17=frontier initial
  query_source : final.indices 18=initial.indices 18
  query_count : final.indices 19=queries initial
  final_frontier : final.indices 31=finalEnd (order initial) (rightRank initial)
    (leftRank initial) (leftSource initial) (frontier initial)
  right_words : ∀ β<rightRank initial,∀ i<order initial,
    readComplex final.memory (final.indices 16) (order initial*β+i)=
      readComplex initial.memory (rightSource initial) (rightRank initial*i+β)
  left_words : ∀ α<leftRank initial,∀ i<order initial,
    readComplex final.memory (final.indices 17) (order initial*α+i)=
      conj (readComplex initial.memory (leftSource initial) (leftRank initial*i+α))
  memory : ∀ x,x<frontier initial ∨
    finalEnd (order initial) (rightRank initial) (leftRank initial)
      (leftSource initial) (frontier initial)  ≤  x → final.memory x=initial.memory x
  indices : ∀ i,42110 ≤ i → (i<112400 ∨ 112500 ≤ i) → final.indices i=initial.indices i
  registers : ∀ i,32 ≤ i → final.registers i=initial.registers i

end NLALocalIterationCauchyWeightsData
end

