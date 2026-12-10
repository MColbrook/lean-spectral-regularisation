module

public import SpectralRegularisation.Implementation.BrentKungRawSaturationDivisionCallWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawSaturationNormalizationCall
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungRawSaturationProgram

/-- Actual coefficient scanning discovers the quotient's true count and
degree. Monicity proves its charged normalization leaves the polynomial itself. -/
theorem normalization_trace (power P base : ℕ) (p : Polynomial ℂ) (hp : p.Monic)
    (hSupport : p.degree < (P : WithBot ℕ)) (s : MachineState)
    (hpc : s.pc=address power 7) (hP : s.indices 0=P) (hBase : s.indices 15=base)
    (hWords : ∀ i < P,readComplex s.memory base i=p.coeff i) :
    ∃ ticks final,execute (saturationProgram power) ticks s=some final ∧
      final.pc=address power 8 ∧ final.indices 1=p.natDegree ∧
      final.indices 16=p.natDegree+1 ∧ final.indices 16 ≤ P ∧ final.indices 15=base ∧
      (∀ i < p.natDegree+1,readComplex final.memory base i=p.coeff i) ∧
      (∀ x,x < base ∨ base+2*(p.natDegree+1) ≤ x → final.memory x=s.memory x) ∧
      (∀ i,7 ≤ i → i≠16 → final.indices i=s.indices i) ∧
      (∀ i,10 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 30*P+19 := by
  have hLeading : p.leadingCoeff=1 := hp
  have hScaled : NLAComplexPolynomialScale.scaledPolynomial p p.leadingCoeff=p := by
    ext i
    simp only [NLAComplexPolynomialScale.scaledPolynomial_coeff,hLeading,div_one]
  obtain ⟨ticks,result,he,hh,hPc,hOut,hClock⟩:=
    NLAPolynomialNormalization.normalizationProgram_correct P base p {s with pc:=0} rfl hP hBase hSupport hWords
  have hCount : result.indices 16=p.natDegree+1 := by
    simpa only [if_neg hp.ne_zero] using hOut.count
  have hCoeff : ∀ i < p.natDegree+1,readComplex result.memory base i=p.coeff i := by
    simpa only [hCount,hScaled] using hOut.coefficients
  have hMemory : ∀ x,x < base ∨ base+2*(p.natDegree+1) ≤ x → result.memory x=s.memory x := by
    simpa only [hCount] using hOut.memory
  refine ⟨ticks+1,callResult power 7 8 result,
    execute_call power 7 8 NLAPolynomialNormalization.normalizationProgram (by decide) rfl s result hpc ticks he hh,
    rfl,hOut.degree,hCount,hOut.count_le,?_,hCoeff,hMemory,hOut.indices,hOut.registers,by omega⟩
  exact (hOut.indices 15 (by decide) (by decide)).trans hBase

end NLABrentKungRawSaturationNormalizationCall
end
