module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantProgramDraftWork
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

/-! Specifications for the determinant program. `DivisionsDefined` concerns the divisors at
instructions actually reached during the run. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation NLAPolynomialDegree

def sourceMatrix (k source : ℕ) (memory : ℕ→ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  fun row col=>readComplex memory source (row.val*k+col.val)

def DivisionsDefined (p : Program) (initial : MachineState) (ticks : ℕ) : Prop :=
  ∀ t < ticks,∀ u,execute p t initial=some u →
    ∀ dst numerator denominator next,
      p[u.pc]?=some (.div dst numerator denominator next) → u.registers denominator ≠ 0

def clock (k : ℕ) : ℕ := 200*(k+1)^3

def StandaloneClaim : Prop :=
  ∀ (k source arena : ℕ) (s : MachineState),s.pc=0 →
    s.indices 0=k → s.indices 15=source → s.indices 17=arena → source+2*k*k ≤ arena →
    ∃ ticks f,execute determinantProgram ticks s=some f ∧ Halted determinantProgram f ∧
      ticks ≤ clock k ∧ DivisionsDefined determinantProgram s ticks ∧
      (⟨f.registers 8,f.registers 9⟩:ℂ)=(sourceMatrix k source s.memory).det ∧
      f.indices 0=k ∧ f.indices 16=arena ∧ f.indices 17=arena+2*k*k ∧
      (∀ x : ℕ,x < arena ∨ arena+2*k*k ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,42700 ≤ i → f.indices i=s.indices i) ∧
      (∀ i : ℕ,32 ≤ i → f.registers i=s.registers i)

def CallerClaim : Prop :=
  ∀ (before after : Program) (stop : Instruction) (k source arena : ℕ) (s : MachineState),
    s.pc=before.length → s.indices 0=k → s.indices 15=source → s.indices 17=arena → source+2*k*k ≤ arena →
    ∃ ticks f,execute (embedProgram before determinantProgram after stop) ticks s=some f ∧
      (embedProgram before determinantProgram after stop)[f.pc]?=some stop ∧
      ticks ≤ clock k ∧ DivisionsDefined (embedProgram before determinantProgram after stop) s ticks ∧
      (⟨f.registers 8,f.registers 9⟩:ℂ)=(sourceMatrix k source s.memory).det ∧
      f.indices 0=k ∧ f.indices 16=arena ∧ f.indices 17=arena+2*k*k ∧
      (∀ x : ℕ,x < arena ∨ arena+2*k*k ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,42700 ≤ i → f.indices i=s.indices i) ∧
      (∀ i : ℕ,32 ≤ i → f.registers i=s.registers i)

end NLAExactPivotDeterminantDraft
