module

public import SpectralRegularisation.Implementation.RootBatchTaxicabCountStateWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
namespace NLARootBatchTaxicabCount
open DeterministicSpectralRegularisation

theorem next_row {a s : MachineState} {k : ℕ} (h : AtRow a s k) (live : Inputs a)
    (hk : k < a.indices 0) : AtRow a (advanced s) (k+1) := by
  have eq := (read_current h live hk).2
  have bump : increment s = if a.registers 114001 ^ 2 < scoreAt a k then 1 else 0 := by
    rw [increment,h.threshold,eq]
  constructor
  · rfl
  · simpa [advanced,counted,writeState] using h.one
  · simpa [advanced,counted,writeState] using h.two
  · simpa [advanced,counted,writeState] using h.zero
  · simp [advanced,h.cursor]
  · simp [advanced,h.alpha]; omega
  · simp [advanced,h.beta]; omega
  · simp [advanced,h.gap]; omega
  · simp [advanced,h.destination]; omega
  · simpa [advanced,counted,writeState] using h.base
  · simp [advanced,counted,writeState,h.count,bump,prefixCount]
  · simpa [advanced,counted,writeState] using h.dimension
  · simpa [advanced,counted,writeState,scoreState,readState] using h.threshold
  · simpa [advanced,counted,writeState,scoreState,readState] using h.imagZero
  · intro j prop
    obtain ⟨p1,p2,range⟩ := prop
    simp [advanced,counted,writeState,Function.update_apply,p1,p2,
      show j≠131401 by omega,show j≠131402 by omega,show j≠131403 by omega,
      show j≠131404 by omega,show j≠131408 by omega,h.indices j ⟨p1,p2,range⟩]
  · intro j hj
    simp [advanced,counted,writeState,scoreState,readState,Function.update_apply,
      show j≠131410 by omega,show j≠131411 by omega,show j≠131412 by omega,
      show j≠131413 by omega,show j≠131414 by omega,show j≠131415 by omega,h.reals j hj]
  · intro j outside
    have old := h.memory j (show j < a.indices 31 ∨ a.indices 31+2*k ≤ j by omega)
    simp [advanced,counted,writeState,scoreState,readState,Function.update_apply, h.destination,
      show j≠a.indices 31+2*k+1 by omega,show j≠a.indices 31+2*k by omega,old]
  · intro i hi
    by_cases same : i=k
    · subst i
      simp [advanced,counted,writeState,Function.update_apply,h.destination,eq]
    · have old := h.scores i (by omega)
      simp [advanced,counted,writeState,Function.update_apply,h.destination,same,
        show a.indices 31+2*i≠a.indices 31+2*k+1 by omega,
        show a.indices 31+2*i≠a.indices 31+2*k by omega,
        show a.indices 31+2*i+1≠a.indices 31+2*k+1 by omega,
        show a.indices 31+2*i+1≠a.indices 31+2*k by omega,old.1,old.2,scoreState,readState]

theorem take_row {a s : MachineState} {k : ℕ} (h : AtRow a s k) (live : Inputs a)
    (hk : k < a.indices 0) : ∃ t, t ≤ 17 ∧ execute program t s = some (advanced s) := by
  let g := {s with pc := 13}
  have guard : execute program 1 s = some g := by
    simp [execute,step,program,h.pc,h.cursor,h.dimension,hk,g]
  have ng : g.memory (g.indices 131403) ≠ 0 := (read_current h live hk).1
  obtain ⟨t,cost,out⟩ := row_execution g rfl ng h.one h.two h.imagZero
  exact ⟨1+t,by omega,by rw [execute_add,guard,Option.bind_some]; exact out⟩

theorem run_rows (a : MachineState) (live : Inputs a) (k : ℕ) (bound : k ≤ a.indices 0) :
    ∃ t s, t ≤ 17*k ∧ execute program t (initialized a) = some s ∧ AtRow a s k := by
  induction k with
  | zero => exact ⟨0,initialized a,by decide,rfl,initial_row a⟩
  | succ k ih =>
    obtain ⟨t,s,cost,prior,h⟩ := ih (by omega)
    obtain ⟨u,steps,body⟩ := take_row h live (by omega)
    exact ⟨t+u,advanced s,by omega,by rw [execute_add,prior,Option.bind_some,body],
      next_row h live (by omega)⟩

end NLARootBatchTaxicabCount
end
