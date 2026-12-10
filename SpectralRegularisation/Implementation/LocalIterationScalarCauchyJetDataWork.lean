module

public import SpectralRegularisation.Implementation.LocalIterationScalarCauchyJetProgramWork

@[expose] public section

/-! Concrete heap contract for the next scalar J/J' producer. The only
input facts concern actual source intervals and query/pole disjointness.
The complete execution theorem is not yet asserted in this module. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationScalarCauchyJetData
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALocalIterationScalarCauchyJetProgram

def order (s : MachineState) : ℕ := s.indices 0
def queries (s : MachineState) : ℕ := s.indices 1
def frontier (s : MachineState) : ℕ := s.indices 31
def poleWords (s : MachineState) : ℕ → ℂ := readComplex s.memory (s.indices 15)
def leftWords (s : MachineState) : ℕ → ℂ := readComplex s.memory (s.indices 16)
def rightWords (s : MachineState) : ℕ → ℂ := readComplex s.memory (s.indices 17)
def queryWords (s : MachineState) : ℕ → ℂ := readComplex s.memory (s.indices 18)

structure SourcesBefore (s : MachineState) : Prop where
  poles : s.indices 15+2*order s ≤ NLALocalIterationScalarCauchyJetData.frontier s
  left : s.indices 16+2*order s ≤ NLALocalIterationScalarCauchyJetData.frontier s
  right : s.indices 17+2*order s ≤ NLALocalIterationScalarCauchyJetData.frontier s
  query : s.indices 18+2*queries s ≤ NLALocalIterationScalarCauchyJetData.frontier s

def Away (s : MachineState) : Prop :=
  ∀ j<queries s,∀ i<order s,queryWords s j≠poleWords s i

structure Result (initial final : MachineState) : Prop where
  count : final.indices 0=queries initial
  value_pointer : final.indices 15=valueBase (order initial) (queries initial)
    (NLALocalIterationScalarCauchyJetData.frontier initial)
  derivative_pointer : final.indices 16=derivativeBase (order initial) (queries initial)
    (NLALocalIterationScalarCauchyJetData.frontier initial)
  final_frontier : final.indices 17=finalEnd (order initial) (queries initial)
    (NLALocalIterationScalarCauchyJetData.frontier initial)
  values : ∀ j<queries initial,readComplex final.memory (final.indices 15) j=
    NLAScalarCauchyNumeratorAlgebra.cauchySum (order initial)
      (poleWords initial) (leftWords initial) (rightWords initial) (queryWords initial j)
  derivatives : ∀ j<queries initial,readComplex final.memory (final.indices 16) j=
    NLALocalIterationCauchyDerivativeAlgebra.derivativeSum (order initial)
      (poleWords initial) (leftWords initial) (rightWords initial) (queryWords initial j)
  memory : ∀ x,x<NLALocalIterationScalarCauchyJetData.frontier initial ∨
    finalEnd (order initial) (queries initial) (NLALocalIterationScalarCauchyJetData.frontier initial) ≤ x →
    final.memory x=initial.memory x
  indices : ∀ i,42110 ≤ i → (i < 99000 ∨ 99100 ≤ i) →
    (i < 112000 ∨ 112300 ≤ i) → final.indices i=initial.indices i
  registers : ∀ i,32 ≤ i → final.registers i=initial.registers i

end NLALocalIterationScalarCauchyJetData
end
