module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLANaturalIndexSSA
open DeterministicSpectralRegularisation NLANaturalIndexCode

def sources : Assignment → List ℕ
  | .literal _ _ => []
  | .add _ l r | .sub _ l r | .mul _ l r => [l,r]

/-- A finite syntactic certificate: distinct destinations, no self-read and
no later write to an operand. This does not evaluate a RAM program. -/
def Safe : List Assignment → Prop
  | [] => True
  | a::tail => destination a ∉ sources a ∧
    (∀ b ∈ tail, destination a ≠ destination b) ∧
    (∀ j ∈ sources a, ∀ b ∈ tail, j ≠ destination b) ∧ Safe tail

instance safeDecidable (code : List Assignment) : Decidable (Safe code) := by
  induction code with
  | nil => exact isTrue trivial
  | cons a tail ih =>
    change Decidable (destination a ∉ sources a ∧
      (∀ b ∈ tail, destination a ≠ destination b) ∧
      (∀ j ∈ sources a, ∀ b ∈ tail, j ≠ destination b) ∧ Safe tail)
    letI : Decidable (Safe tail) := ih
    infer_instance

theorem value_congr (a : Assignment) (f g : ℕ → ℕ)
    (h : ∀ j ∈ sources a, f j = g j) : value a f = value a g := by
  cases a with
  | literal d v => rfl
  | add d l r => exact congrArg₂ (·+·) (h l (by simp [sources])) (h r (by simp [sources]))
  | sub d l r => exact congrArg₂ (·-·) (h l (by simp [sources])) (h r (by simp [sources]))
  | mul d l r => exact congrArg₂ (·*·) (h l (by simp [sources])) (h r (by simp [sources]))

/-- All equations refer to final registers. Safe code permits this sharing,
avoiding exponential expansion of intermediate update functions. -/
theorem run_equations (code : List Assignment) (hSafe : Safe code) (s : MachineState) :
    ∀ a ∈ code, (run code s).indices (destination a) = value a (run code s).indices := by
  induction code generalizing s with
  | nil => simp
  | cons a tail ih =>
    rcases hSafe with ⟨hSelf,hDest,hSources,hTail⟩
    have hOperands (j : ℕ) (hj : j ∈ sources a) :
        (run tail (applyAssignment a s)).indices j = s.indices j := by
      have hNe : j ≠ destination a := by
        intro heq
        exact hSelf (heq ▸ hj)
      exact (run_index_outside tail (applyAssignment a s) j (hSources j hj)).trans
        (Function.update_of_ne hNe _ _)
    intro b hb
    rcases List.mem_cons.mp hb with hba|hb
    · subst b
      change (run tail (applyAssignment a s)).indices (destination a) =
        value a (run tail (applyAssignment a s)).indices
      have hWritten := run_index_outside tail (applyAssignment a s) (destination a) hDest
      rw [hWritten]
      rw [show (applyAssignment a s).indices (destination a) = value a s.indices by simp [applyAssignment]]
      change value a s.indices = value a (run tail (applyAssignment a s)).indices
      exact value_congr a s.indices _ (by intro j hj;exact (hOperands j hj).symm)
    · exact ih hTail (applyAssignment a s) b hb

end NLANaturalIndexSSA
