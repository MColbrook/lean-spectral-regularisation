module

/- Actual guarded normalization of the extracted high derivative. The exact
   degree, monicity and unit-disk root domain are proved from the original
   polynomial promises, not supplied as a recursive-call oracle. -/
public import SpectralRegularisation.Implementation.HighDerivativeDomainWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAHighDerivativeNormalization
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAHighDerivativeAlgebra NLAHighDerivativeDomain

theorem normalizedDerivative_natDegree (p : ℂ[X]) (m l : ℕ) (hl : l ≤ m)
    (hMonic : p.Monic) (hDegree : p.natDegree=m) : (normalizedDerivative p l).natDegree=m-l := by
  have hLeading : (derivative^[l] p).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (derivative_ne_zero p m l hl hMonic hDegree)
  unfold normalizedDerivative NLAComplexPolynomialScale.scaledPolynomial
  rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero hLeading))]
  exact derivative_natDegree p m l hl hMonic hDegree

theorem normalizationProgram_derivative_correct (m l output : ℕ) (hl : l ≤ m) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1)
    (initial : MachineState) (hpc : initial.pc=0) (hCount : initial.indices 0=m-l+1)
    (hBase : initial.indices 15=output)
    (hWords : ∀ i < m-l+1, readComplex initial.memory output i=(derivative^[l] p).coeff i) :
    ∃ ticks final, execute NLAPolynomialNormalization.normalizationProgram ticks initial=some final ∧
      Halted NLAPolynomialNormalization.normalizationProgram final ∧ final.pc=48 ∧
      ticks ≤ 30*(m-l+1)+18 ∧ final.indices 0=m-l+1 ∧
      final.indices 1=m-l ∧ final.indices 16=m-l+1 ∧
      (normalizedDerivative p l).Monic ∧ (normalizedDerivative p l).natDegree=m-l ∧
      (∀ z : ℂ, (normalizedDerivative p l).IsRoot z → ‖z‖ ≤ 1) ∧
      (∀ i < m-l+1, readComplex final.memory output i=(normalizedDerivative p l).coeff i) ∧
      (∀ x, x < output ∨ output+2*(m-l+1) ≤ x → final.memory x=initial.memory x) ∧
      (∀ i, 7 ≤ i → i≠16 → final.indices i=initial.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=initial.registers i) := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hOut,hClock⟩ :=
    NLAPolynomialNormalization.normalizationProgram_correct (m-l+1) output (derivative^[l] p)
      initial hpc hCount hBase (derivative_support p m l hDegree.le) hWords
  have hK : final.indices 16=m-l+1 := by
    rw [hOut.count,if_neg (derivative_ne_zero p m l hl hMonic hDegree),derivative_natDegree p m l hl hMonic hDegree]
  refine ⟨ticks,final,hRun,hHalt,hPc,hClock,hOut.input_count,
    hOut.degree.trans (derivative_natDegree p m l hl hMonic hDegree),hK,
    normalizedDerivative_monic p m l hl hMonic hDegree,
    normalizedDerivative_natDegree p m l hl hMonic hDegree,
    normalizedDerivative_disk p m l hl hMonic hDegree hDisk,?_,?_,hOut.indices,hOut.registers⟩
  · intro i hi
    exact hOut.coefficients i (by rw [hK];exact hi)
  · intro x hx
    exact hOut.memory x (by rw [hK];exact hx)

end NLAHighDerivativeNormalization
end
