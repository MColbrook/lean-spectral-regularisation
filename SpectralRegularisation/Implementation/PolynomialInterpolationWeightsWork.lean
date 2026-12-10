module

/- Actual weight-array generation. The supplied denominator words are the
   node-product derivative evaluations, not weights or a nonzero certificate.
   The eventual complete interpolation prefix will compute that table. -/
public import SpectralRegularisation.Implementation.ComplexQuotientArrayWork
public import SpectralRegularisation.Implementation.PolynomialInterpolationAlgebraWork

@[expose] public section

noncomputable section
namespace NLAPolynomialInterpolationWeights
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAComplexQuotientArrayProgram
open NLAPolynomialInterpolationAlgebra

theorem weightsProgram_correct (m source denominators output : ℕ) (points values : ℕ → ℂ)
    (hDistinct : Set.InjOn points (Finset.range m))
    (hSeparateValues : source+2*m ≤ output ∨ output+2*m ≤ source)
    (hSeparateDenominators : denominators+2*m ≤ output ∨ output+2*m ≤ denominators)
    (s : MachineState) (hpc : s.pc = 0) (hCount : s.indices 0 = m)
    (hSource : s.indices 15 = source) (hDenominators : s.indices 16 = denominators)
    (hOutput : s.indices 17 = output)
    (hValues : ∀ i < m, readComplex s.memory source i = values i)
    (hDerivatives : ∀ i < m, readComplex s.memory denominators i =
      (pointProduct m points).derivative.eval (points i)) :
    ∃ ticks final, execute arrayProgram ticks s = some final ∧ Halted arrayProgram final ∧
      ticks ≤ 31*m+9 ∧ final.pc = 39 ∧
      (∀ i < m, readComplex final.memory output i = nodeWeight m points values i) ∧
      (∀ z, z < output ∨ output+2*m ≤ z → final.memory z = s.memory z) ∧
      (∀ r, 2750 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 8 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨ticks,final,he,hh,ht,hp,hCountFinal,hw,hm,hi,hr⟩ :=
    NLAComplexQuotientArray.arrayProgram_correct m source denominators output values
      (fun i => (pointProduct m points).derivative.eval (points i)) hSeparateValues hSeparateDenominators
      (derivative_eval_ne_zero m points hDistinct) s hpc hCount hSource hDenominators hOutput hValues hDerivatives
  exact ⟨ticks,final,he,hh,ht,hp,hw,hm,hi,hr⟩

theorem weightsProgram_in_caller (before after : Program) (stop : Instruction)
    (m source denominators output : ℕ) (points values : ℕ → ℂ)
    (hDistinct : Set.InjOn points (Finset.range m))
    (hSeparateValues : source+2*m ≤ output ∨ output+2*m ≤ source)
    (hSeparateDenominators : denominators+2*m ≤ output ∨ output+2*m ≤ denominators)
    (s : MachineState) (hpc : s.pc = before.length) (hCount : s.indices 0 = m)
    (hSource : s.indices 15 = source) (hDenominators : s.indices 16 = denominators)
    (hOutput : s.indices 17 = output)
    (hValues : ∀ i < m, readComplex s.memory source i = values i)
    (hDerivatives : ∀ i < m, readComplex s.memory denominators i =
      (pointProduct m points).derivative.eval (points i)) :
    ∃ ticks final, execute (embedProgram before arrayProgram after stop) ticks s = some final ∧
      (embedProgram before arrayProgram after stop)[final.pc]? = some stop ∧
      ticks ≤ 31*m+9 ∧ final.pc = before.length+39 ∧
      (∀ i < m, readComplex final.memory output i = nodeWeight m points values i) ∧
      (∀ z, z < output ∨ output+2*m ≤ z → final.memory z = s.memory z) ∧
      (∀ r, 2750 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 8 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨ticks,final,he,hStop,ht,hp,hCountFinal,hw,hm,hi,hr⟩ :=
    NLAComplexQuotientArray.arrayProgram_in_caller before after stop m source denominators output values
      (fun i => (pointProduct m points).derivative.eval (points i)) hSeparateValues hSeparateDenominators
      (derivative_eval_ne_zero m points hDistinct) s hpc hCount hSource hDenominators hOutput hValues hDerivatives
  exact ⟨ticks,final,he,hStop,ht,hp,hw,hm,hi,hr⟩

end NLAPolynomialInterpolationWeights
