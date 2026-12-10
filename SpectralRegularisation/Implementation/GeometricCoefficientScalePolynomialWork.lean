module

public import SpectralRegularisation.Implementation.GeometricCoefficientScaleExecutionWork

@[expose] public section

/-! Polynomial interpretation of the actual geometric coefficient scaler.
Mathlib's pinned comp_C_mul_X_coeff is reused with attribution. The routine
still reads ordinary coefficient words; the output polynomial is derived. -/
noncomputable section
set_option autoImplicit false
namespace NLAGeometricCoefficientScalePolynomial
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAGeometricCoefficientScaleMachine

def scaledPolynomial (alpha rho : ℝ) (p : ℂ[X]) : ℂ[X] :=
  C (alpha:ℂ)*p.comp (C (rho:ℂ)*X)

theorem scaledPolynomial_coeff (alpha rho : ℝ) (p : ℂ[X]) (j : ℕ) :
    (scaledPolynomial alpha rho p).coeff j=p.coeff j*((alpha*rho^j:ℝ):ℂ) := by
  simp [scaledPolynomial,coeff_C_mul,comp_C_mul_X_coeff]
  ring

theorem scaledPolynomial_degree_lt (N : ℕ) (alpha rho : ℝ) (p : ℂ[X])
    (hp : p.degree<(N:WithBot ℕ)) : (scaledPolynomial alpha rho p).degree<(N:WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  rw [scaledPolynomial_coeff]
  have hz : p.coeff j=0 := coeff_eq_zero_of_degree_lt
    (lt_of_lt_of_le hp (by exact_mod_cast hj))
  rw [hz,zero_mul]

theorem scaleProgram_polynomial_correct (N base : ℕ) (alpha rho : ℝ) (p : ℂ[X])
    (hp : p.degree<(N:WithBot ℕ)) (initial : MachineState)
    (hpc : initial.pc=0) (hN : initial.indices 0=N) (hBase : initial.indices 15=base)
    (hAlpha : initial.registers 8=alpha) (hRho : initial.registers 9=rho)
    (hWords : ∀ j < N,readComplex initial.memory base j=p.coeff j) :
    (scaledPolynomial alpha rho p).degree<(N:WithBot ℕ) ∧
    ∃ final,execute scaleProgram (11*N+6) initial=some final ∧ Halted scaleProgram final ∧
      final.pc=16 ∧ final.indices 0=N ∧ final.indices 1=N ∧ final.indices 15=base ∧
      final.registers 2=alpha*rho^N ∧
      (∀ j < N,readComplex final.memory base j=(scaledPolynomial alpha rho p).coeff j) ∧
      (∀ x,x < base ∨ base+2*N ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,6 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,3 ≤ i → final.registers i=initial.registers i) := by
  obtain ⟨final,hRun,hHalt,hPc,hCount,hCounter,hSource,hPower,hRead,hMemory,hIndex,hReal⟩:=
    NLAGeometricCoefficientScaleExecution.scaleProgram_correct N base alpha rho initial hpc hN hBase hAlpha hRho
  refine ⟨scaledPolynomial_degree_lt N alpha rho p hp,final,hRun,hHalt,hPc,hCount,hCounter,hSource,hPower,?_,hMemory,hIndex,hReal⟩
  intro j hj
  rw [hRead j hj,hWords j hj,scaledPolynomial_coeff]

theorem scaleProgram_polynomial_in_caller (before after : Program) (stop : Instruction)
    (N base : ℕ) (alpha rho : ℝ) (p : ℂ[X]) (hp : p.degree<(N:WithBot ℕ)) (initial : MachineState)
    (hpc : initial.pc=before.length) (hN : initial.indices 0=N) (hBase : initial.indices 15=base)
    (hAlpha : initial.registers 8=alpha) (hRho : initial.registers 9=rho)
    (hWords : ∀ j < N,readComplex initial.memory base j=p.coeff j) :
    (scaledPolynomial alpha rho p).degree<(N:WithBot ℕ) ∧
    ∃ final,execute (embedProgram before scaleProgram after stop) (11*N+6) initial=some final ∧
      (embedProgram before scaleProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+16 ∧ final.indices 0=N ∧ final.indices 1=N ∧ final.indices 15=base ∧
      final.registers 2=alpha*rho^N ∧
      (∀ j < N,readComplex final.memory base j=(scaledPolynomial alpha rho p).coeff j) ∧
      (∀ x,x < base ∨ base+2*N ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,6 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,3 ≤ i → final.registers i=initial.registers i) := by
  obtain ⟨final,hRun,hStop,hPc,hCount,hCounter,hSource,hPower,hRead,hMemory,hIndex,hReal⟩:=
    NLAGeometricCoefficientScaleExecution.scaleProgram_in_caller before after stop N base alpha rho
      initial hpc hN hBase hAlpha hRho
  refine ⟨scaledPolynomial_degree_lt N alpha rho p hp,final,hRun,hStop,hPc,hCount,hCounter,hSource,hPower,?_,hMemory,hIndex,hReal⟩
  intro j hj
  rw [hRead j hj,hWords j hj,scaledPolynomial_coeff]

end NLAGeometricCoefficientScalePolynomial
end
