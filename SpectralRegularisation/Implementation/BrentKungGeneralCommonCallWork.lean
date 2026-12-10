module

public import SpectralRegularisation.Implementation.BrentKungGeneralSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungGeneralCommonCall
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungGeneralProgram NLABrentKungRawSaturationAlgebra NLABrentKungCommonZeroAlgebra

theorem common_trace (backend : UniformBackend) (power NW NV NF wbase vbase fbase B : ℕ) (hPower : 0 < power)
    (W v f : Polynomial ℂ) (hW : W ≠ 0) (hWSupport : W.degree < (NW : WithBot ℕ))
    (hVSupport : v.degree < (NV : WithBot ℕ)) (hFSupport : f.degree < (NF : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B) (hFBefore : fbase+2*NF ≤ B)
    (initial : MachineState) (hpc : initial.pc=address backend power 1) (hInput : NLABrentKungRawCommonZeroSetup.Inputs NW NV NF wbase vbase fbase B initial)
    (hWWords : ∀ i < NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i < NV,readComplex initial.memory vbase i=v.coeff i)
    (hFWords : ∀ i < NF,readComplex initial.memory fbase i=f.coeff i) :
    let M:=computedModulus W v
    let D:=computedDivisor W v
    ∃ ticks final,execute (generalProgram backend power) ticks initial=some final ∧
      final.pc=address backend power 2 ∧
      M.Monic ∧ IsCoprime M v ∧ D.Monic ∧ D*M=NLABrentKungRawPowerGeometry.normalizedModulus W ∧
      final.indices 0=M.natDegree+1 ∧ final.indices 1=M.natDegree ∧ M.natDegree ≤ W.natDegree ∧
      final.indices 19=(if 0<(commonGcd D f).natDegree then 1 else 0) ∧
      (final.indices 19=1 ↔ ∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z) ∧
      (final.indices 19=0 ↔ ¬∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z) ∧
      (∀ i < M.natDegree+1,readComplex final.memory (final.indices 16) i=M.coeff i) ∧
      final.indices 20=D.natDegree+1 ∧
      (∀ i < D.natDegree+1,readComplex final.memory (final.indices 21) i=D.coeff i) ∧
      final.indices 21+2*(D.natDegree+1) ≤ final.indices 16 ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(M.natDegree+1) ≤ final.indices 17 ∧
      final.indices 18=B ∧
      (∀ x,x < B ∨ final.indices 17 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,29200 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ NLABrentKungRawCommonZeroExecution.rawCommonClock power NW NV NF W.natDegree D.natDegree+1 := by
  obtain ⟨ticks,result,hRun,hHalt,hPc,hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,hFlag,
      hYes,hNo,hWords,hDCount,hDWords,hDSpan,hBase,hSpan,hB,hMemory,hIndices,hReals,hClock⟩:=
    NLABrentKungRawCommonZeroExecution.rawCommonZeroProgram_correct power NW NV NF wbase vbase fbase B hPower
      W v f hW hWSupport hVSupport hFSupport hWBefore hVBefore hFBefore {initial with pc:=0} rfl
      ⟨hInput.modulus_count,hInput.denominator_count,hInput.numerator_count,hInput.modulus,
        hInput.denominator,hInput.numerator,hInput.arena⟩ hWWords hVWords hFWords
  refine ⟨ticks+1,callResult backend power 1 2 result,
    execute_call backend power 1 2 (NLABrentKungRawCommonZeroProgram.rawCommonZeroProgram power)
      (by decide) rfl initial result hpc ticks hRun hHalt,rfl,
    hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,hFlag,hYes,hNo,hWords,hDCount,
    hDWords,hDSpan,hBase,hSpan,hB,hMemory,hIndices,hReals,?_⟩
  push_cast
  linarith

end NLABrentKungGeneralCommonCall
end
