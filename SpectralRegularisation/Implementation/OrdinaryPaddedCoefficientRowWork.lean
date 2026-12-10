module

public import SpectralRegularisation.Implementation.PolynomialPadCopyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAOrdinaryPaddedCoefficientRow
open DeterministicSpectralRegularisation NLAPolynomialDegree

def sourcePolynomial (memory : ℕ→ℝ) (source count : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range count,Polynomial.monomial i (readComplex memory source i)

theorem sourcePolynomial_coeff (memory : ℕ→ℝ) (source count i : ℕ) :
    (sourcePolynomial memory source count).coeff i=
      if i< count then readComplex memory source i else 0 := by
  classical
  simp [sourcePolynomial,Polynomial.coeff_sum,Polynomial.coeff_monomial,eq_comm]

theorem rowProgram_correct (capacity count source output : ℕ) (hCount : count≤ capacity)
    (hSeparate : count=0 ∨ output+2*capacity≤ source ∨ source+2*count≤ output)
    (s : MachineState) (hp : s.pc=0)
    (h0 : s.indices 0=capacity) (h1 : s.indices 1=count)
    (hSource : s.indices 16=source) (hOutput : s.indices 17=output) :
    ∃ticks final,execute NLAPolynomialPadCopy.padCopyProgram ticks s=some final ∧
      Halted NLAPolynomialPadCopy.padCopyProgram final ∧
      (∀i,i< capacity → readComplex final.memory output i=
        if i< count then readComplex s.memory source i else 0) ∧
      (∀x,x< output ∨ output+2*capacity≤ x → final.memory x=s.memory x) ∧
      (∀i,34≤ i → final.indices i=s.indices i) ∧
      (∀i,1≤ i → final.registers i=s.registers i) ∧
      ticks≤19*capacity+27 := by
  obtain ⟨ticks,final,he,hh,hpc,h,hClock⟩:=
    NLAPolynomialPadCopy.padCopyProgram_correct capacity count source output
      (sourcePolynomial s.memory source count) hCount hSeparate s hp h0 h1 hSource hOutput
      (by intro i hi;simpa only [sourcePolynomial_coeff,if_pos hi])
  refine ⟨ticks,final,he,hh,?_,h.memory,h.indices,h.registers,hClock⟩
  intro i hi
  rw [h.coefficients i hi,NLANewtonReciprocal.truncate_coeff,sourcePolynomial_coeff]
  split_ifs <;> rfl

end NLAOrdinaryPaddedCoefficientRow
