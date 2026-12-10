module

public import SpectralRegularisation.Implementation.LocalIterationCauchyEntryProgramWork

@[expose] public section

/-! The entry body reads its actual counters and storage pointers.
Ranks are independent, row/column bounds come from the eventual ordinary
loop guards, and query/pole disjointness remains a history obligation. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyEntryData
open DeterministicSpectralRegularisation NLAPolynomialDegree

def order (t : MachineState) : ℕ := t.indices 112600
def rightRank (t : MachineState) : ℕ := t.indices 112601
def leftRank (t : MachineState) : ℕ := t.indices 112602
def queries (t : MachineState) : ℕ := t.indices 112603
def poleSource (t : MachineState) : ℕ := t.indices 112604
def rightSource (t : MachineState) : ℕ := t.indices 112605
def leftSource (t : MachineState) : ℕ := t.indices 112606
def querySource (t : MachineState) : ℕ := t.indices 112607
def frontier (t : MachineState) : ℕ := t.indices 112608
def valueTarget (t : MachineState) : ℕ := t.indices 112609
def derivativeTarget (t : MachineState) : ℕ := t.indices 112610
def leftRow (t : MachineState) : ℕ := t.indices 112611
def rightRow (t : MachineState) : ℕ := t.indices 112612
def poleWords (t : MachineState) : ℕ → ℂ := readComplex t.memory (poleSource t)
def leftWords (t : MachineState) : ℕ → ℂ :=
  fun i=>readComplex t.memory (leftSource t) (order t*leftRow t+i)
def rightWords (t : MachineState) : ℕ → ℂ :=
  fun i=>readComplex t.memory (rightSource t) (order t*rightRow t+i)
def queryWords (t : MachineState) : ℕ → ℂ := readComplex t.memory (querySource t)

structure SourcesBefore (t : MachineState) : Prop where
  left_row : leftRow t<leftRank t
  right_row : rightRow t<rightRank t
  poles : poleSource t+2*order t ≤ min (valueTarget t) (derivativeTarget t)
  left : leftSource t+2*order t*leftRank t ≤ min (valueTarget t) (derivativeTarget t)
  right : rightSource t+2*order t*rightRank t ≤ min (valueTarget t) (derivativeTarget t)
  query : querySource t+2*queries t ≤ min (valueTarget t) (derivativeTarget t)
  value_output : valueTarget t+2*queries t ≤ frontier t
  derivative_output : derivativeTarget t+2*queries t ≤ frontier t
  outputs_separate : valueTarget t+2*queries t ≤ derivativeTarget t ∨
    derivativeTarget t+2*queries t ≤ valueTarget t

def Away (t : MachineState) : Prop :=
  ∀ j<queries t,∀ i<order t,queryWords t j ≠ poleWords t i

structure Result (initial final : MachineState) : Prop where
  final_frontier : final.indices 17=
    NLALocalIterationScalarCauchyJetProgram.finalEnd (order initial) (queries initial) (frontier initial)
  values : ∀ j<queries initial,readComplex final.memory (valueTarget initial) j=
    NLAScalarCauchyNumeratorAlgebra.cauchySum (order initial)
      (poleWords initial) (leftWords initial) (rightWords initial) (queryWords initial j)
  derivatives : ∀ j<queries initial,readComplex final.memory (derivativeTarget initial) j=
    NLALocalIterationCauchyDerivativeAlgebra.derivativeSum (order initial)
      (poleWords initial) (leftWords initial) (rightWords initial) (queryWords initial j)
  memory : ∀ x,(x<valueTarget initial ∨ valueTarget initial+2*queries initial ≤ x) →
    (x<derivativeTarget initial ∨ derivativeTarget initial+2*queries initial ≤ x) →
    (x<frontier initial ∨ NLALocalIterationScalarCauchyJetProgram.finalEnd
      (order initial) (queries initial) (frontier initial) ≤ x) →
    final.memory x=initial.memory x
  indices : ∀ i,42110 ≤ i → (i<99000 ∨ 99100 ≤ i) →
    (i<112000 ∨ 112300 ≤ i) → (i<112620 ∨ 112700 ≤ i) →
    final.indices i=initial.indices i
  registers : ∀ i,32 ≤ i → final.registers i=initial.registers i

end NLALocalIterationCauchyEntryData
end

