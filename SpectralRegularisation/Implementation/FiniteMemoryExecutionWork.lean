module

public import SpectralRegularisation

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAFiniteMemoryExecution
open DeterministicSpectralRegularisation

/-- Each actual instruction writes at most one ordinary memory word. -/
theorem step_finite_high (p : Program) (s t : MachineState) (h : step p s=some t) :
    ∃ stop, ∀ x, stop ≤ x → t.memory x=s.memory x := by
  cases hi : p[s.pc]? with
  | none => simp [step,hi] at h
  | some ins =>
    cases ins <;> simp only [step,hi,Option.bind_some] at h
    all_goals dsimp at h
    all_goals try (cases h;exact ⟨0,by intros;rfl⟩)
    case div dst a b next =>
      by_cases hb : s.registers b=0
      · simp [hb] at h
      · rw [if_neg hb] at h
        cases h
        exact ⟨0,by intros;rfl⟩
    case write addr src next =>
      cases h
      refine ⟨s.indices addr+1,?_⟩
      intro x hx
      exact Function.update_of_ne (by omega) _ _
    case halt => simp at h

/-- A finite actual trace has a finite upper memory frame. This asserts no
asymptotic space or maximum-address bound. -/
theorem execute_finite_high (p : Program) (ticks : ℕ) (s t : MachineState)
    (h : execute p ticks s=some t) : ∃ stop, ∀ x, stop ≤ x → t.memory x=s.memory x := by
  induction ticks generalizing s with
  | zero =>
    simp only [execute,Option.some.injEq] at h
    subst t
    exact ⟨0,by intros;rfl⟩
  | succ ticks ih =>
    cases hs : step p s with
    | none => simp [execute,hs] at h
    | some next =>
      have he : execute p ticks next=some t := by simpa only [execute,hs,Option.bind_some] using h
      obtain ⟨a,ha⟩ := step_finite_high p s next hs
      obtain ⟨b,hb⟩ := ih next he
      refine ⟨max a b,?_⟩
      intro x hx
      exact (hb x (le_trans (le_max_right a b) hx)).trans (ha x (le_trans (le_max_left a b) hx))

end NLAFiniteMemoryExecution

