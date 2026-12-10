module

public import SpectralRegularisation.Implementation.IndividualMatrixVectorWork
public import SpectralRegularisation.Implementation.RootSeedColumnTransposeExactWork

@[expose] public section

/-! Raw-span-only boundary approved by Root before implementation.
The actual producer will transpose Y and run the attributed one-column
ordinary matrix kernel twice. Its output row is the ordinary q-transpose*Y.
Nat104000..104999 is private; all REAL>=8 are preserved. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleDirectionProducts
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLAIndividualMatrixVector Matrix
open scoped Matrix

def sourceX (initial : MachineState) : CMatrix (initial.indices 0) :=
  readMatrix initial.memory (initial.indices 91088) (initial.indices 0)

def sourceY (initial : MachineState) : CMatrix (initial.indices 0) :=
  readMatrix initial.memory (initial.indices 91089) (initial.indices 0)

def sourceQ (initial : MachineState) : Fin (initial.indices 0) → ℂ :=
  readVector (initial.indices 0) initial.memory (initial.indices 91092)

structure Result (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  u_pointer : final.indices 91094=initial.indices 31+2*(initial.indices 0*initial.indices 0)
  row_pointer : final.indices 91095=initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0
  end_pointer : final.indices 91096=initial.indices 31+2*(initial.indices 0*initial.indices 0)+4*initial.indices 0
  frontier : final.indices 31=final.indices 91096
  bits : final.indices 4500=initial.indices 4500
  metadata : ∀ i,15 ≤ i → i ≤ 35 → i ≠ 31 → final.indices i=initial.indices i
  high_indices : ∀ i,90000 ≤ i → (i < 104000 ∨ 105000 ≤ i) →
    i ≠ 91094 → i ≠ 91095 → i ≠ 91096 → final.indices i=initial.indices i
  reals : ∀ i,8 ≤ i → final.registers i=initial.registers i
  memory : ∀ a,a < initial.indices 31 ∨ final.indices 31 ≤ a → final.memory a=initial.memory a
  transpose_words : readMatrix final.memory (initial.indices 31) (initial.indices 0)=(sourceY initial).transpose
  u_words : readVector (initial.indices 0) final.memory (final.indices 91094)=sourceX initial *ᵥ sourceQ initial
  row_words : readVector (initial.indices 0) final.memory (final.indices 91095)=sourceQ initial ᵥ* sourceY initial

end NLARootOldPoleDirectionProducts
end
