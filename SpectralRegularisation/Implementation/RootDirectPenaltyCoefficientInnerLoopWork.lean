module

public import SpectralRegularisation.Implementation.RootDirectPenaltyCoefficientInvariantWork
public import SpectralRegularisation.Implementation.RootDirectPenaltyCoefficientStepsWork

@[expose] public section

/-! Attributed remaining-count loop induction, as in the checked natural
power/squared-sum producers. Every guard and final test is charged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDirectPenaltyCoefficient
open DeterministicSpectralRegularisation

theorem inner_remaining (initial : MachineState) (i remaining : ℕ) :
    ∀ (j : ℕ) (s : MachineState),j+remaining=order initial → s.pc=28 →
      Inner initial i j s →
      ∃ final,execute coefficientProgram (18*remaining+1) s=some final ∧
        final.pc=46 ∧ Inner initial i (order initial) final := by
  induction remaining with
  | zero =>
    intro j s hj hp h
    have he : j=order initial := by omega
    subst j
    have hN : s.indices 0=order initial := h.indices 0 (by decide)
    have hg : ¬s.indices 118024<s.indices 0 := by rw [h.counter,hN];omega
    exact ⟨{s with pc:=46},by simpa using inner_stop_execution s hp hg,rfl,h.pc_transfer 46⟩
  | succ remaining ih =>
    intro j s hj hp h
    have hN : s.indices 0=order initial := h.indices 0 (by decide)
    have hg : s.indices 118024<s.indices 0 := by rw [h.counter,hN];omega
    have hStep:=inner_iteration_execution s hp hg h.one
    obtain ⟨final,he,hpc,hr⟩:=ih (j+1) (innerNext s) (by omega) rfl h.next
    refine ⟨final,?_,hpc,hr⟩
    rw [show 18*(remaining+1)+1=18+(18*remaining+1) by omega,
      execute_add,hStep,Option.bind_some]
    exact he

theorem row_iteration {initial s : MachineState} {i : ℕ} (hp : s.pc=19)
    (h : Outer initial i s) (hi : i<order initial) :
    ∃ final,execute coefficientProgram (18*order initial+19) s=some final ∧
      final.pc=19 ∧ Outer initial (i+1) final := by
  have hN : s.indices 0=order initial := h.indices 0 (by decide)
  have hg : s.indices 118023<s.indices 0 := by rw [h.counter,hN];exact hi
  have hStart:=row_start_execution s hp hg h.one h.zero
  obtain ⟨done,he,hpc,hDone⟩:=inner_remaining initial i (order initial) 0 (rowStarted s)
    (by omega) rfl h.row_started
  have hFinish:=row_finish_execution done hpc hDone.one
  refine ⟨rowNext done,?_,rfl,hDone.row_next⟩
  rw [show 18*order initial+19=9+((18*order initial+1)+9) by omega,
    execute_add,hStart,Option.bind_some,execute_add,he,Option.bind_some]
  exact hFinish

end NLARootDirectPenaltyCoefficient
end
