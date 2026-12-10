module

public import SpectralRegularisation.Implementation.LocalIterationCauchyMatrixProgramWork
public import SpectralRegularisation.Implementation.LocalIterationCauchyWeightsDataWork

@[expose] public section

/-! Entry-major physical J/J-prime arrays for independent ranks r and s.
The input is actual transposed storage from the weights prefix. This
contract is a target for the nested-loop proof; no execution theorem is
asserted by this definitions-only module. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyMatrixData
open DeterministicSpectralRegularisation NLAPolynomialDegree NLALocalIterationCauchyWeightsData

def valueBase (_n _r _s _m B : ℕ) : ℕ := B
def derivativeBase (_n r s m B : ℕ) : ℕ := B+2*m*r*s
def scratchBase (_n r s m B : ℕ) : ℕ := B+4*m*r*s
def arenaAfter (n m : ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => start
  | count+1 => NLALocalIterationScalarCauchyJetProgram.finalEnd n m (arenaAfter n m start count)
def finalEnd (n r s m B : ℕ) : ℕ := arenaAfter n m (scratchBase n r s m B) (r*s)
def entryIndex (r m α β j : ℕ) : ℕ := (α*r+β)*m+j
def poleWords (t : MachineState) : ℕ → ℂ := readComplex t.memory (t.indices 15)
def leftWords (t : MachineState) (α : ℕ) : ℕ → ℂ :=
  fun i=>readComplex t.memory (leftSource t) (order t*α+i)
def rightWords (t : MachineState) (β : ℕ) : ℕ → ℂ :=
  fun i=>readComplex t.memory (rightSource t) (order t*β+i)
def queryWords (t : MachineState) : ℕ → ℂ := readComplex t.memory (t.indices 18)
def entryValue (t : MachineState) (α β j : ℕ) : ℂ :=
  NLAScalarCauchyNumeratorAlgebra.cauchySum (order t)
    (poleWords t) (leftWords t α) (rightWords t β) (queryWords t j)
def entryDerivative (t : MachineState) (α β j : ℕ) : ℂ :=
  NLALocalIterationCauchyDerivativeAlgebra.derivativeSum (order t)
    (poleWords t) (leftWords t α) (rightWords t β) (queryWords t j)
def Away (t : MachineState) : Prop :=
  ∀ j<queries t,∀ i<order t,queryWords t j ≠ poleWords t i

structure Result (initial final : MachineState) : Prop where
  query_count : final.indices 0=queries initial
  left_rank : final.indices 1=leftRank initial
  right_rank : final.indices 2=rightRank initial
  value_pointer : final.indices 15=frontier initial
  derivative_pointer : final.indices 16=derivativeBase (order initial) (rightRank initial)
    (leftRank initial) (queries initial) (frontier initial)
  final_frontier : final.indices 17=finalEnd (order initial) (rightRank initial)
    (leftRank initial) (queries initial) (frontier initial)
  arena : final.indices 31=finalEnd (order initial) (rightRank initial)
    (leftRank initial) (queries initial) (frontier initial)
  values : ∀ α<leftRank initial,∀ β<rightRank initial,∀ j<queries initial,
    readComplex final.memory (final.indices 15)
      (entryIndex (rightRank initial) (queries initial) α β j)=entryValue initial α β j
  derivatives : ∀ α<leftRank initial,∀ β<rightRank initial,∀ j<queries initial,
    readComplex final.memory (final.indices 16)
      (entryIndex (rightRank initial) (queries initial) α β j)=entryDerivative initial α β j
  memory : ∀ x,x<frontier initial ∨ finalEnd (order initial) (rightRank initial)
    (leftRank initial) (queries initial) (frontier initial) ≤ x → final.memory x=initial.memory x
  indices : ∀ i,42110 ≤ i → (i<99000 ∨ 99100 ≤ i) →
    (i<112000 ∨ 113000 ≤ i) → final.indices i=initial.indices i
  registers : ∀ i,32 ≤ i → final.registers i=initial.registers i

end NLALocalIterationCauchyMatrixData
end

