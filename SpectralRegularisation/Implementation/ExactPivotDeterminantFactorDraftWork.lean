module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantPreservationDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantDomainDraftWork

@[expose] public section

/-! Eight-instruction factor computation, using the actual nonzero pivot norm. No complex
division opcode or inverse input is added. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation

def factorNumerators (s : MachineState) : ℕ→ℝ :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update s.registers 12 (s.registers 6*s.registers 4))
      11 (s.registers 7*s.registers 5))
      12 (s.registers 6*s.registers 4+s.registers 7*s.registers 5))
      13 (s.registers 7*s.registers 4))
      11 (s.registers 6*s.registers 5))
      13 (s.registers 7*s.registers 4-s.registers 6*s.registers 5)

def factorState (s : MachineState) : MachineState :=
  { s with
    pc := 97
    registers := Function.update (Function.update (factorNumerators s)
      12 ((s.registers 6*s.registers 4+s.registers 7*s.registers 5)/s.registers 10))
      13 ((s.registers 7*s.registers 4-s.registers 6*s.registers 5)/s.registers 10) }

theorem factor_execute (s : MachineState) (hp : s.pc=89)
    (hDen : s.registers 10 ≠ 0) : execute determinantProgram 8 s=some (factorState s) := by
  simp [execute,step,determinantProgram,hp,hDen,factorNumerators,factorState]

theorem factor_value (s : MachineState)
    (hNorm : s.registers 10=s.registers 4*s.registers 4+s.registers 5*s.registers 5) :
    (⟨(factorState s).registers 12,(factorState s).registers 13⟩:ℂ)=
      (⟨s.registers 6,s.registers 7⟩:ℂ)/(⟨s.registers 4,s.registers 5⟩:ℂ) := by
  apply Complex.ext <;>
    simp [factorState,factorNumerators,hNorm,Complex.div_re,Complex.div_im,Complex.normSq_apply,
      add_div,sub_div]

theorem factor_from_nonzero_pivot (s : MachineState) (hp : s.pc=89)
    (hPivot : (⟨s.registers 4,s.registers 5⟩:ℂ) ≠ 0)
    (hNorm : s.registers 10=s.registers 4*s.registers 4+s.registers 5*s.registers 5) :
    execute determinantProgram 8 s=some (factorState s) ∧
      DivisionsDefined determinantProgram s 8 ∧
      (⟨(factorState s).registers 12,(factorState s).registers 13⟩:ℂ)=
        (⟨s.registers 6,s.registers 7⟩:ℂ)/(⟨s.registers 4,s.registers 5⟩:ℂ) := by
  have hDen : s.registers 10 ≠ 0 := by
    rw [hNorm]
    exact pivot_normSq_ne_zero (⟨s.registers 4,s.registers 5⟩:ℂ) hPivot
  have he:=factor_execute s hp hDen
  exact ⟨he,successful_execution_divisions_defined determinantProgram s (factorState s) 8 he,
    factor_value s hNorm⟩

end NLAExactPivotDeterminantDraft
