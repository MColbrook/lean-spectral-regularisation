module

/- Actual ordinary-input polynomial differentiation. The count is computed in
   the Nat register file; every coefficient conversion and memory access runs. -/
public import SpectralRegularisation.Implementation.PolynomialDerivativeLoopWork

@[expose] public section

noncomputable section
namespace NLAPolynomialDerivativeProgram
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAPolynomialDerivativeMachine
  NLAPolynomialDerivativeLoop Polynomial

theorem derivativeProgram_in_caller (before after : Program) (stop : Instruction)
    (N source output : ℕ) (c : ℕ → ℂ)
    (hSeparate : source+2*N ≤ output ∨ output+2*(N-1) ≤ source) (s : MachineState)
    (hpc : s.pc = before.length) (hCount : s.indices 0 = N)
    (hSource : s.indices 15 = source) (hOutput : s.indices 16 = output)
    (hWords : ∀ i < N, readComplex s.memory source i = c i) :
    ∃ steps final, execute (embedProgram before derivativeProgram after stop) steps s = some final ∧
      (embedProgram before derivativeProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+20 ∧ steps ≤ 13*(N-1)+8 ∧ final.indices 0 = N-1 ∧
      (∀ i < N-1, readComplex final.memory output i = c (i+1)*((i+1 : ℕ) : ℂ)) ∧
      (∀ x, x < output ∨ output+2*(N-1) ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 7 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 3 ≤ r → final.registers r = s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t,result,he,hh,hp,ht,hCountFinal,hw,hm,hi,hr⟩ :=
    derivativeProgram_correct N source output c hSeparate initial rfl hCount hSource hOutput hWords
  have hStart : relocateState before.length initial = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before derivativeProgram after stop t initial result he
  rw [hStart] at hTrace
  exact ⟨t,relocateState before.length result,hTrace,
    embedProgram_halt_target before derivativeProgram after stop result hh,
    by change before.length+result.pc = _;rw [hp],ht,hCountFinal,hw,hm,hi,hr⟩

theorem derivative_degree_lt (N : ℕ) (p : Polynomial ℂ) (hp : p.degree < (N : WithBot ℕ)) :
    p.derivative.degree < ((N-1 : ℕ) : WithBot ℕ) := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ _).2
  intro i hi
  rw [Polynomial.coeff_derivative]
  have hz := (Polynomial.degree_lt_iff_coeff_zero p N).1 hp (i+1) (by omega)
  rw [hz,zero_mul]

theorem derivativeProgram_polynomial_correct (N source output : ℕ) (p : Polynomial ℂ)
    (hp : p.degree < (N : WithBot ℕ))
    (hSeparate : source+2*N ≤ output ∨ output+2*(N-1) ≤ source) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = N)
    (hSource : s.indices 15 = source) (hOutput : s.indices 16 = output)
    (hWords : ∀ i < N, readComplex s.memory source i = p.coeff i) :
    p.derivative.degree < ((N-1 : ℕ) : WithBot ℕ) ∧
    ∃ steps final, execute derivativeProgram steps s = some final ∧ Halted derivativeProgram final ∧
      final.pc = 20 ∧ steps ≤ 13*(N-1)+8 ∧ final.indices 0 = N-1 ∧
      (∀ i < N-1, readComplex final.memory output i = p.derivative.coeff i) ∧
      (∀ x, x < output ∨ output+2*(N-1) ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 7 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 3 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨t,final,he,hh,hpcFinal,ht,hCountFinal,hw,hm,hi,hr⟩ :=
    derivativeProgram_correct N source output p.coeff hSeparate s hpc hCount hSource hOutput hWords
  refine ⟨derivative_degree_lt N p hp,t,final,he,hh,hpcFinal,ht,hCountFinal,?_,hm,hi,hr⟩
  intro i hi
  simpa only [Polynomial.coeff_derivative,Nat.cast_add,Nat.cast_one] using hw i hi

theorem derivativeProgram_polynomial_in_caller (before after : Program) (stop : Instruction)
    (N source output : ℕ) (p : Polynomial ℂ) (hp : p.degree < (N : WithBot ℕ))
    (hSeparate : source+2*N ≤ output ∨ output+2*(N-1) ≤ source) (s : MachineState)
    (hpc : s.pc = before.length) (hCount : s.indices 0 = N)
    (hSource : s.indices 15 = source) (hOutput : s.indices 16 = output)
    (hWords : ∀ i < N, readComplex s.memory source i = p.coeff i) :
    p.derivative.degree < ((N-1 : ℕ) : WithBot ℕ) ∧
    ∃ steps final, execute (embedProgram before derivativeProgram after stop) steps s = some final ∧
      (embedProgram before derivativeProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+20 ∧ steps ≤ 13*(N-1)+8 ∧ final.indices 0 = N-1 ∧
      (∀ i < N-1, readComplex final.memory output i = p.derivative.coeff i) ∧
      (∀ x, x < output ∨ output+2*(N-1) ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 7 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 3 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨t,final,he,hh,hpcFinal,ht,hCountFinal,hw,hm,hi,hr⟩ :=
    derivativeProgram_in_caller before after stop N source output p.coeff hSeparate s hpc hCount hSource hOutput hWords
  refine ⟨derivative_degree_lt N p hp,t,final,he,hh,hpcFinal,ht,hCountFinal,?_,hm,hi,hr⟩
  intro i hi
  simpa only [Polynomial.coeff_derivative,Nat.cast_add,Nat.cast_one] using hw i hi

end NLAPolynomialDerivativeProgram
