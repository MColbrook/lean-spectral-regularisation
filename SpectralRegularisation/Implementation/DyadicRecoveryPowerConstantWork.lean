module

public import SpectralRegularisation.Implementation.DyadicRecoveryPowerDataWork

@[expose] public section

/-! The final charged constant addition. It changes only the real part of
the coefficient at zero; every other coefficient and the source indices
are retained. Its input row is produced by the modular-square loop. -/
noncomputable section
set_option autoImplicit false
namespace NLADyadicRecoveryPowerConstant
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLADyadicRecoveryPowerProgram

def constantState (s : MachineState) : MachineState :=
  {s with
    pc := 4
    registers := Function.update (Function.update
      (Function.update s.registers 0 (s.memory (s.indices 32005))) 1 1) 0
      (s.memory (s.indices 32005)+1)
    memory := Function.update s.memory (s.indices 32005)
      (s.memory (s.indices 32005)+1)}

theorem constant_execute (s : MachineState) (hpc : s.pc=0) :
    execute constantProgram 4 s=some (constantState s) := by
  simp [execute,step,constantProgram,hpc,constantState]

theorem constant_halted (s : MachineState) : Halted constantProgram (constantState s) := by
  simp [Halted,constantProgram,constantState]

theorem constant_words (m B : ℕ) (p : Polynomial ℂ) (s : MachineState)
    (hPointer : s.indices 32005=B)
    (hWords : ∀ i < m,readComplex s.memory B i=p.coeff i) :
    ∀ i < m,readComplex (constantState s).memory B i=(1+p).coeff i := by
  intro i hi
  have hRe:=congrArg Complex.re (hWords i hi)
  have hIm:=congrArg Complex.im (hWords i hi)
  have hImaginary : B+2*i+1≠B := by omega
  apply Complex.ext
  · by_cases h : i=0
    · subst i
      simpa [readComplex,constantState,hPointer,Polynomial.coeff_add,
        Polynomial.coeff_one,add_comm] using congrArg (fun x : ℝ=>x+1) hRe
    · have hReal : B+2*i≠B := by omega
      change Function.update s.memory (s.indices 32005)
          (s.memory (s.indices 32005)+1) (B+2*i)=((1+p).coeff i).re
      rw [hPointer,Function.update_of_ne hReal]
      simpa [readComplex,Polynomial.coeff_add,Polynomial.coeff_one,h,Ne.symm h] using hRe
  · change Function.update s.memory (s.indices 32005)
        (s.memory (s.indices 32005)+1) (B+2*i+1)=((1+p).coeff i).im
    rw [hPointer,Function.update_of_ne hImaginary]
    by_cases h : i=0 <;>
      simpa [readComplex,Polynomial.coeff_add,Polynomial.coeff_one,h,Nat.add_assoc] using hIm

theorem constant_memory_frame (s : MachineState) (x : ℕ) (hx : x≠s.indices 32005) :
    (constantState s).memory x=s.memory x := by
  exact Function.update_of_ne hx _ _

theorem constant_index_frame (s : MachineState) : (constantState s).indices=s.indices := rfl

theorem constant_real_frame (s : MachineState) (r : ℕ) (hr : 2≤r) :
    (constantState s).registers r=s.registers r := by
  simp [constantState,Function.update_of_ne,show r≠0 by omega,show r≠1 by omega]

end NLADyadicRecoveryPowerConstant
end
