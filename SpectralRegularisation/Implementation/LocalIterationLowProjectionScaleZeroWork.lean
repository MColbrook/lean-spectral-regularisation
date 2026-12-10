module

public import SpectralRegularisation.Implementation.LocalIterationLowProjectionScaleDataWork

@[expose] public section

/-! Actual zero-divisor branch. It writes a literal complex zero and has
no division instruction or scalar-division kernel call. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowProjectionScaleZero
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationLowProjectionScaleProgram

def zeroed (s : MachineState) : MachineState :=
  {s with
    pc:=2
    memory:=Function.update (Function.update s.memory (s.indices 119075) (s.registers 82))
      (s.indices 119076) (s.registers 82)}

theorem zero_correct (P t : ℕ) (s : MachineState) (hp : s.pc=0)
    (hP : s.indices 119075=P+2*t) (hI : s.indices 119076=P+2*t+1) (hz : s.registers 82=0) :
    ∃ final,execute zeroProgram 2 s=some final ∧ Halted zeroProgram final ∧
      readComplex final.memory P t=0 ∧
      (∀ a : ℕ,a < P+2*t ∨ P+2*t+2 <= a → final.memory a=s.memory a) ∧
      final.indices=s.indices ∧ final.registers=s.registers := by
  refine ⟨zeroed s,?_,?_,?_,?_,rfl,rfl⟩
  · simp [execute,step,zeroProgram,hp,zeroed]
  · simp [Halted,zeroProgram,zeroed]
  · apply Complex.ext <;> simp [zeroed,readComplex,hP,hI,hz]
  · intro a ha
    rw [show (zeroed s).memory a=
      (Function.update (Function.update s.memory (s.indices 119075) (s.registers 82))
        (s.indices 119076) (s.registers 82)) a by rfl,
      Function.update_of_ne (by rw [hI];omega),
      Function.update_of_ne (by rw [hP];omega)]

end NLALocalIterationLowProjectionScaleZero
end
