module

public import SpectralRegularisation.Implementation.RootDirectPenaltyCoefficientFinishWork
public import SpectralRegularisation.Implementation.RootDirectPenaltyCoefficientInnerLoopWork

@[expose] public section

/-! Charged outer induction. The final row comparison and both output
multiplications are included in the constant3 suffix. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDirectPenaltyCoefficient
open DeterministicSpectralRegularisation

theorem outer_remaining (initial : MachineState) (remaining : ℕ) :
    ∀ (i : ℕ) (s : MachineState),i+remaining=order initial → s.pc=19 →
      Outer initial i s →
      ∃ final,execute coefficientProgram ((18*order initial+19)*remaining+3) s=some final ∧
        Halted coefficientProgram final ∧ final.pc=57 ∧ Result initial final := by
  induction remaining with
  | zero =>
    intro i s hi hp h
    have he : i=order initial := by omega
    subst i
    have hN : s.indices 0=order initial := h.indices 0 (by decide)
    have hg : ¬s.indices 118023<s.indices 0 := by rw [h.counter,hN];omega
    exact ⟨finished s,by simpa using ending_execution s hp hg,
      ending_halted s,rfl,finished_result h⟩
  | succ remaining ih =>
    intro i s hi hp h
    obtain ⟨next,ht,hpc,hNext⟩:=row_iteration hp h (by omega)
    obtain ⟨final,he,hh,hf,hResult⟩:=ih (i+1) next (by omega) hpc hNext
    refine ⟨final,?_,hh,hf,hResult⟩
    rw [show (18*order initial+19)*(remaining+1)+3=
        (18*order initial+19)+((18*order initial+19)*remaining+3) by ring,
      execute_add,ht,Option.bind_some]
    exact he

end NLARootDirectPenaltyCoefficient
end
