module

public import SpectralRegularisation.Implementation.DyadicRecoveryPowerDataWork

@[expose] public section

/-! Charged construction of the initial ordinary X array. The zero words
are the actual preceding zero-kernel output, not an input array witness in
the final frontend. Arbitrary initial real/index scratch is supported. -/
noncomputable section
set_option autoImplicit false
namespace NLADyadicRecoveryPowerInitial
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLADyadicRecoveryPowerProgram NLADyadicRecoveryPowerData

def initialXState (s : MachineState) : MachineState :=
  {s with
    pc := 2
    registers := Function.update s.registers 0 1
    memory := Function.update s.memory (s.indices 32016) 1}

theorem initial_zero_arguments (radix m B : ℕ) (s : MachineState)
    (hm : s.indices 32000=m) (hB : s.indices 32003=B) :
    let a:=prepared radix 0 1 (initialAssignments radix) s
    a.indices 0=2*m ∧ a.indices 16=B := by
  constructor <;> simp [prepared,callResult,relocateState,initialAssignments,run,
    applyAssignment,destination,value,hm,hB] <;> ring

theorem initialX_execute (s : MachineState) (hpc : s.pc=0) :
    execute initialXProgram 2 s=some (initialXState s) := by
  simp [execute,step,initialXProgram,hpc,initialXState]

theorem initialX_halted (s : MachineState) : Halted initialXProgram (initialXState s) := by
  simp [Halted,initialXProgram,initialXState]

theorem initialX_words (m B : ℕ) (hm : 2≤m) (s : MachineState)
    (hPointer : s.indices 32016=B+2) (hZero : ∀ n < 2*m,s.memory (B+n)=0) :
    ∀ i < m,readComplex (initialXState s).memory B i=(Polynomial.X:Polynomial ℂ).coeff i := by
  intro i hi
  have hImaginary : B+2*i+1≠B+2 := by omega
  have hZeroReal:=hZero (2*i) (by omega)
  have hZeroImaginary:=hZero (2*i+1) (by omega)
  apply Complex.ext
  · by_cases h : i=1
    · subst i
      simp [readComplex,initialXState,hPointer,Polynomial.coeff_X]
    · have hReal : B+2*i≠B+2 := by omega
      change Function.update s.memory (s.indices 32016) 1 (B+2*i) =
        ((Polynomial.X:Polynomial ℂ).coeff i).re
      rw [hPointer,Function.update_of_ne hReal]
      simpa [Polynomial.coeff_X,Ne.symm h] using hZeroReal
  · by_cases h : i=1
    · subst i
      simpa [readComplex,initialXState,hPointer,Polynomial.coeff_X,Nat.add_assoc] using hZeroImaginary
    · simp [readComplex,initialXState,hPointer,hImaginary,hZeroImaginary,Polynomial.coeff_X,Ne.symm h,Nat.add_assoc]

theorem initialX_memory_frame (s : MachineState) (x : ℕ) (hx : x≠s.indices 32016) :
    (initialXState s).memory x=s.memory x := by
  exact Function.update_of_ne hx _ _

theorem initialX_index_frame (s : MachineState) : (initialXState s).indices=s.indices := rfl

theorem initialX_real_frame (s : MachineState) (r : ℕ) (hr : 1≤r) :
    (initialXState s).registers r=s.registers r := by
  exact Function.update_of_ne (by omega : r≠0) _ _

end NLADyadicRecoveryPowerInitial
end
