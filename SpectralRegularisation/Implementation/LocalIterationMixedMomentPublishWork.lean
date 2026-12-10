module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentProgramWork

@[expose] public section

/-! Literal scalar publication reads the computed quadratic form's real
word and writes a paired complex real value. Negative values are retained. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentPublish
open DeterministicSpectralRegularisation NLAPolynomialDegree NLALocalIterationMixedMomentProgram

def published (s : MachineState) : MachineState := {s with
  pc:=5,registers:=Function.update (Function.update s.registers 82 0) 80 (s.memory (s.indices 116014)),
  indices:=Function.update s.indices 116065 (s.indices 116064+s.indices 116091),
  memory:=Function.update (Function.update s.memory (s.indices 116064) (s.memory (s.indices 116014)))
    (s.indices 116064+s.indices 116091) 0}

theorem publish_correct (s : MachineState) (hp : s.pc=0) (hOne : s.indices 116091=1) :
    execute publishProgram 5 s=some (published s) ∧ Halted publishProgram (published s) ∧
      (published s).pc=5 ∧
      readComplex (published s).memory (s.indices 116064) 0=(s.memory (s.indices 116014):ℂ) ∧
      (∀ a : ℕ,a≠s.indices 116064 → a≠s.indices 116064+1 → (published s).memory a=s.memory a) ∧
      (∀ i,i≠116065 → (published s).indices i=s.indices i) ∧
      (∀ i,83 ≤ i → (published s).registers i=s.registers i) := by
  refine ⟨?_,rfl,rfl,?_,?_,?_,?_⟩
  · simp [execute,step,publishProgram,hp,published]
  · apply Complex.ext <;> simp [readComplex,published,hOne,Function.update_apply]
  · intro a h0 h1
    simp [published,hOne,Function.update_of_ne h0,Function.update_of_ne h1]
  · intro i hi
    simp [published,Function.update_of_ne hi]
  · intro i hi
    simp [published,show i≠80 by omega,show i≠82 by omega]

end NLALocalIterationMixedMomentPublish
end
