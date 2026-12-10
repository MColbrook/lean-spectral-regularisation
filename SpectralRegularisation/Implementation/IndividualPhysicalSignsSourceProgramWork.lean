module

public import SpectralRegularisation.Implementation.IndividualDyadicSignsWork
public import SpectralRegularisation.Implementation.MemoryBaseCompilerProgramWork

@[expose] public section

/-! Source-first ordinary-array sign layout and decidable static freshness.
The finite static check is reduced by Lean's kernel, with no native execution. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualPhysicalSigns
open DeterministicSpectralRegularisation NLAMemoryBaseCompiler

def sourceProgram : Program := marshalledDirectionsProgram 1 false true
def translatedProgram : Program := compile 110900 110901 sourceProgram
def virtualLeft (n : ℕ) : ℕ := 10000*(n+1)^2
def virtualRight (n : ℕ) : ℕ := virtualLeft n+2*n^2
def virtualWeights (n : ℕ) : ℕ := virtualRight n+2*n^2
def arenaLength (n : ℕ) : ℕ := virtualWeights n+n

def freshInstructionCheck (base scratch : ℕ) : Instruction → Bool
  | .read _ a _ | .write a _ _ | .indexToReal _ a _ => decide (a≠base ∧ a≠scratch)
  | .indexLiteral d _ _ => decide (d≠base ∧ d≠scratch)
  | .indexAdd d a b _ | .indexSub d a b _ | .indexMul d a b _ =>
      decide (d≠base ∧ d≠scratch ∧ a≠base ∧ a≠scratch ∧ b≠base ∧ b≠scratch)
  | .indexBranchLT a b _ _ => decide (a≠base ∧ a≠scratch ∧ b≠base ∧ b≠scratch)
  | _ => true

theorem freshInstructionCheck_sound (base scratch : ℕ) (instruction : Instruction)
    (h : freshInstructionCheck base scratch instruction=true) :
    freshInstruction base scratch instruction := by
  cases instruction <;> simpa only [freshInstructionCheck,freshInstruction,decide_eq_true_eq] using h

theorem source_fresh : Fresh 110900 110901 sourceProgram := by
  have hAll : sourceProgram.all (freshInstructionCheck 110900 110901)=true := by decide +kernel
  refine ⟨by decide,?_⟩
  intro instruction hInstruction
  exact freshInstructionCheck_sound 110900 110901 instruction
    ((List.all_eq_true.mp hAll) instruction hInstruction)

theorem arena_layout (n : ℕ) :
    scaledOutputBase n n+2*n ≤ virtualLeft n ∧
    virtualLeft n+2*n^2 ≤ virtualRight n ∧
    virtualRight n+2*n^2 ≤ virtualWeights n ∧
    virtualWeights n+n=arenaLength n ∧
    arenaLength n ≤ 10005*(n+1)^2 := by
  refine ⟨?_,le_rfl,le_rfl,rfl,?_⟩
  · simp only [scaledOutputBase,twoPassRightBase,outerSignBase,outerCoefficientBase,virtualLeft]
    nlinarith only [Nat.zero_le n, Nat.zero_le (n*n)]
  · simp only [arenaLength,virtualWeights,virtualRight,virtualLeft]
    nlinarith only [Nat.zero_le n, Nat.zero_le (n*n)]

end NLAIndividualPhysicalSigns
end
