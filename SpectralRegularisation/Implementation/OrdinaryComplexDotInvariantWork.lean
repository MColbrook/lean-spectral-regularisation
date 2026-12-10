module

public import SpectralRegularisation.Implementation.OrdinaryComplexDotProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAOrdinaryComplexDotInvariant
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAOrdinaryComplexDotProgram

def prefixValue (initial : MachineState) (j : ℕ) : ℂ :=
  ∑ i ∈ Finset.range j, readComplex initial.memory (initial.indices 15) i *
    readComplex initial.memory (initial.indices 16) (initial.indices 1*i)

structure Valid (initial : MachineState) (j : ℕ) (s : MachineState) : Prop where
  pc_eq : s.pc=8
  memory_eq : s.memory=initial.memory
  count_eq : s.indices 0=initial.indices 0
  stride_eq : s.indices 1=initial.indices 1
  counter_eq : s.indices 2=j
  one_eq : s.indices 3=1
  two_eq : s.indices 4=2
  step_eq : s.indices 5=2*initial.indices 1
  left_eq : s.indices 6=initial.indices 15+2*j
  right_eq : s.indices 7=initial.indices 16+2*initial.indices 1*j
  sum_re : s.registers 0=(prefixValue initial j).re
  sum_im : s.registers 1=(prefixValue initial j).im
  indices_high : ∀r,11≤r → s.indices r=initial.indices r
  registers_high : ∀r,8≤r → s.registers r=initial.registers r

theorem body_memory (s : MachineState) : (bodyResult s).memory=s.memory := rfl

theorem body_indices_high (s : MachineState) (r : ℕ) (hr : 11≤r) :
    (bodyResult s).indices r=s.indices r := by
  simp [bodyResult,advanced,arithmetic,loaded,
    Function.update_of_ne (by omega : r≠2),Function.update_of_ne (by omega : r≠6),
    Function.update_of_ne (by omega : r≠7),Function.update_of_ne (by omega : r≠8),
    Function.update_of_ne (by omega : r≠9)]

theorem body_registers_high (s : MachineState) (r : ℕ) (hr : 8≤r) :
    (bodyResult s).registers r=s.registers r := by
  simp [bodyResult,advanced,arithmetic,loaded,
    Function.update_of_ne (by omega : r≠0),Function.update_of_ne (by omega : r≠1),
    Function.update_of_ne (by omega : r≠2),Function.update_of_ne (by omega : r≠3),
    Function.update_of_ne (by omega : r≠4),Function.update_of_ne (by omega : r≠5),
    Function.update_of_ne (by omega : r≠6),Function.update_of_ne (by omega : r≠7)]

theorem initialized_valid (initial : MachineState) :
    Valid initial 0 (initialized initial) := by
  constructor
  · rfl
  · rfl
  · simp [initialized]
  · simp [initialized]
  · simp [initialized]
  · simp [initialized]
  · simp [initialized]
  · simp [initialized,Nat.mul_comm]
  · simp [initialized]
  · simp [initialized]
  · simp [initialized,prefixValue]
  · simp [initialized,prefixValue]
  · intro r hr
    simp [initialized,Function.update_of_ne (by omega : r≠2),
      Function.update_of_ne (by omega : r≠3),Function.update_of_ne (by omega : r≠4),
      Function.update_of_ne (by omega : r≠5),Function.update_of_ne (by omega : r≠6),
      Function.update_of_ne (by omega : r≠7)]
  · intro r hr
    simp [initialized,Function.update_of_ne (by omega : r≠0),
      Function.update_of_ne (by omega : r≠1)]

theorem body_valid (initial s : MachineState) (j : ℕ) (h : Valid initial j s) :
    Valid initial (j+1) (bodyResult s) := by
  have hm := h.memory_eq
  constructor
  · rfl
  · exact h.memory_eq
  · simpa [bodyResult,advanced,arithmetic,loaded] using h.count_eq
  · simpa [bodyResult,advanced,arithmetic,loaded] using h.stride_eq
  · simp [bodyResult,advanced,arithmetic,loaded,h.counter_eq,h.one_eq]
  · simpa [bodyResult,advanced,arithmetic,loaded] using h.one_eq
  · simpa [bodyResult,advanced,arithmetic,loaded] using h.two_eq
  · simpa [bodyResult,advanced,arithmetic,loaded] using h.step_eq
  · simp [bodyResult,advanced,arithmetic,loaded,h.left_eq,h.two_eq]
    omega
  · simp [bodyResult,advanced,arithmetic,loaded,h.right_eq,h.step_eq]
    ring
  · simp [bodyResult,advanced,arithmetic,loaded,h.one_eq,h.left_eq,h.right_eq,
      h.sum_re,hm,prefixValue,Finset.sum_range_succ,Complex.add_re,Complex.mul_re,
      readComplex]
    congr 2 <;> congr 1 <;> ring
  · simp [bodyResult,advanced,arithmetic,loaded,h.one_eq,h.left_eq,h.right_eq,
      h.sum_im,hm,prefixValue,Finset.sum_range_succ,Complex.add_im,Complex.mul_im,
      readComplex]
    congr 2 <;> congr 1 <;> ring
  · intro r hr
    exact (body_indices_high s r hr).trans (h.indices_high r hr)
  · intro r hr
    exact (body_registers_high s r hr).trans (h.registers_high r hr)

end NLAOrdinaryComplexDotInvariant
