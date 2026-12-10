module

public import SpectralRegularisation.Implementation.LocalIterationLowProjectionScaleCacheWork

@[expose] public section

/-! Ten actual instructions read the current real flag and prepare a
one-word scalar divisor. No division is executed during this preparation. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowProjectionScaleSetup
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAComplexPolynomialScale
open NLALocalIterationLowProjectionScaleProgram NLALocalIterationLowProjectionScaleData

def ready (norms P t : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc:=10
    indices:=Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.indices 119074 (norms+t))
        119077 (2*t)) 119075 (P+2*t)) 119076 (P+2*t+1)) 16 1) 15 (P+2*t)
    registers:=Function.update (Function.update (Function.update (Function.update
      s.registers 80 (s.memory (norms+t))) 82 0) 8 (s.memory (norms+t))) 9 0}

theorem setup_correct {count norms P t : ℕ} (s : MachineState) (hp : s.pc=0)
    (h : Cache count norms P t s) :
    execute setupProgram 10 s=some (ready norms P t s) ∧ Halted setupProgram (ready norms P t s) := by
  constructor
  · simp [execute,step,setupProgram,hp,ready,h.norms_eq,h.source_eq,h.counter,h.two,h.one,h.zero,Nat.mul_comm,Nat.add_assoc]
  · simp [Halted,setupProgram,ready]

theorem ready_index (norms P t : ℕ) (s : MachineState) (i : ℕ)
    (h0 : i≠119074) (h1 : i≠119075) (h2 : i≠119076) (h3 : i≠119077)
    (h4 : i≠15) (h5 : i≠16) : (ready norms P t s).indices i=s.indices i := by
  simp [ready,h0,h1,h2,h3,h4,h5]

theorem ready_protected (norms P t : ℕ) (s : MachineState) (i : ℕ) (hi : Protected i) :
    (ready norms P t s).indices i=s.indices i :=
  ready_index norms P t s i (by unfold Protected at hi;omega) (by unfold Protected at hi;omega)
    (by unfold Protected at hi;omega) (by unfold Protected at hi;omega)
    (by unfold Protected at hi;omega) (by unfold Protected at hi;omega)

theorem ready_outside (norms P t : ℕ) (s : MachineState) (i : ℕ) (hi : Outside i) :
    (ready norms P t s).indices i=s.indices i :=
  ready_index norms P t s i (by unfold Outside at hi;omega) (by unfold Outside at hi;omega)
    (by unfold Outside at hi;omega) (by unfold Outside at hi;omega)
    (by unfold Outside at hi;omega) (by unfold Outside at hi;omega)

theorem ready_reals (norms P t : ℕ) (s : MachineState) (i : ℕ) (hi : 83 <= i) :
    (ready norms P t s).registers i=s.registers i := by
  simp [ready,show i≠80 by omega,show i≠82 by omega,show i≠8 by omega,show i≠9 by omega]

theorem ready_values (norms P t : ℕ) (s : MachineState) :
    (ready norms P t s).indices 15=P+2*t ∧ (ready norms P t s).indices 16=1 ∧
    (ready norms P t s).indices 119075=P+2*t ∧
    (ready norms P t s).indices 119076=P+2*t+1 ∧
    (ready norms P t s).registers 80=s.memory (norms+t) ∧
    (ready norms P t s).registers 82=0 ∧
    leadingValue (ready norms P t s)=(s.memory (norms+t):ℂ) := by
  refine ⟨by simp [ready],by simp [ready],by simp [ready],by simp [ready],
    by simp [ready],by simp [ready],?_⟩
  apply Complex.ext <;> simp [leadingValue,ready]

end NLALocalIterationLowProjectionScaleSetup
end
