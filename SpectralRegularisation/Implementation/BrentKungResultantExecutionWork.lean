module

public import SpectralRegularisation.Implementation.BrentKungResultantAlgebraWork
public import SpectralRegularisation.Implementation.BrentKungGeneralRateCallerWork

@[expose] public section

noncomputable section
namespace NLABrentKungResultantExecution
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungGeneralProgram NLABrentKungGeneralSetup NLABrentKungGeneralRuntime
  NLABrentKungRawSaturationAlgebra

/-- The actually returned ordinary coefficient array represents the full
parameter resultant up to one nonzero scalar, including common zeros,
stationary roots and repeated roots. No intermediate polynomial is supplied. -/
theorem resultantProgram_seven_correct (backend : UniformBackend) (NW NV NF wbase vbase fbase B : ℕ)
    (W v f : Polynomial ℂ) (hW : W ≠ 0) (n : ℕ) (hfNominal : f.natDegree ≤ n) (hvNominal : v.natDegree ≤ n)
    (hWSupport : W.degree<(NW : WithBot ℕ)) (hVSupport : v.degree<(NV : WithBot ℕ))
    (hFSupport : f.degree<(NF : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B) (hFBefore : fbase+2*NF ≤ B)
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs NW NV NF wbase vbase fbase B initial)
    (hWWords : ∀ i<NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i<NV,readComplex initial.memory vbase i=v.coeff i)
    (hFWords : ∀ i<NF,readComplex initial.memory fbase i=f.coeff i) :
    ∃ (g : Polynomial ℂ) (cScale : ℂ) (ticks : ℕ) (final : MachineState),cScale ≠ 0 ∧
      (∀ t : ℂ,W.resultant (f-C t*v) W.natDegree n=cScale*g.eval t) ∧
      execute (generalProgram backend 7) ticks initial=some final ∧ Halted (generalProgram backend 7) final ∧
      final.pc=address backend 7 8 ∧ 0<final.indices 0 ∧ final.indices 0 ≤ W.natDegree+1 ∧
      g.degree<(final.indices 0 : WithBot ℕ) ∧
      (∀ i<final.indices 0,readComplex final.memory (final.indices 16) i=g.coeff i) ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(final.indices 0) ≤ final.indices 17 ∧
      (∀ x,x<B ∨ final.indices 17 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,30100 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ clockConstant backend*majorant backend (rateSize NW NV NF W.natDegree) := by
  obtain ⟨roots,hRoots,hNonzero,ticks,final,hRun,hHalt,hPc,hCount,hWords,hBase,hSpan,hMemory,hIndices,hReals,hClock⟩:=
    NLABrentKungGeneralUniform.generalProgram_seven_with_rate backend NW NV NF wbase vbase fbase B W v f hW
      hWSupport hVSupport hFSupport hWBefore hVBefore hFBefore initial hpc hInput hWWords hVWords hFWords
  obtain ⟨c,hc,hResultant⟩:=NLABrentKungResultantAlgebra.output_resultant_scale W f v hW roots hRoots n hfNominal hvNominal
  have hDegrees:=computed_degrees W v hW
  refine ⟨NLABrentKungGeneralExecution.outputPolynomial W f v roots,c,ticks,final,hc,hResultant,
    hRun,hHalt,hPc,?_,?_,?_,?_,hBase,?_,hMemory,hIndices,hReals,hClock⟩
  · rw [hCount]
    exact NLABrentKungGeneralOutput.outputCount_positive _ _ _ _
  · rw [hCount]
    exact NLABrentKungGeneralOutput.outputCount_le W f v _ W.natDegree (by omega)
  · rw [hCount]
    exact NLABrentKungGeneralOutput.outputPolynomial_degree W f v roots
  · simpa only [hCount] using hWords
  · simpa only [hCount] using hSpan

end NLABrentKungResultantExecution
end
