module

public import SpectralRegularisation.Implementation.BrentKungRawCommonZeroSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawCommonZeroSaturationCall
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungRawCommonZeroProgram NLABrentKungRawSaturationAlgebra NLABrentKungRawSaturationCost

/-- Actual raw saturation inside the larger common-zero controller. -/
theorem saturation_trace (power NW NV wbase vbase B : ℕ) (hPower : 0 < power)
    (W v : Polynomial ℂ) (hW : W≠0) (hWSupport : W.degree < (NW : WithBot ℕ))
    (hVSupport : v.degree < (NV : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B)
    (initial : MachineState) (hpc : initial.pc=address power 1) (hInput : NLABrentKungRawSaturationSetup.Inputs NW NV wbase vbase B initial)
    (hWWords : ∀ i < NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i < NV,readComplex initial.memory vbase i=v.coeff i) :
    let M:=computedModulus W v
    let D:=computedDivisor W v
    ∃ ticks final,execute (rawCommonZeroProgram power) ticks initial=some final ∧
      final.pc=address power 2 ∧
      M.Monic ∧ IsCoprime M v ∧ D.Monic ∧ D*M=NLABrentKungRawPowerGeometry.normalizedModulus W ∧
      final.indices 0=M.natDegree+1 ∧ final.indices 1=M.natDegree ∧ M.natDegree ≤ W.natDegree ∧
      (∀ i < M.natDegree+1,readComplex final.memory (final.indices 16) i=M.coeff i) ∧
      final.indices 27105=D.natDegree+1 ∧
      (∀ i < D.natDegree+1,readComplex final.memory (final.indices 27106) i=D.coeff i) ∧
      final.indices 27106+2*(D.natDegree+1) ≤ final.indices 16 ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(M.natDegree+1) ≤ final.indices 17 ∧
      final.indices 18=B ∧
      (∀ x,x < B ∨ final.indices 17 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,27200 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ saturationClock power NW NV W.natDegree D.natDegree+1 := by
  obtain ⟨ticks,result,hRun,hHalt,hPc,hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,
      hWords,hDCount,hDWords,hDSpan,hBase,hSpan,hB,hMemory,hIndices,hReals,hClock⟩ :=
    NLABrentKungRawSaturationExecution.saturationProgram_correct power NW NV wbase vbase B hPower
      W v hW hWSupport hVSupport hWBefore hVBefore {initial with pc:=0} rfl
      ⟨hInput.modulus_count,hInput.base_count,hInput.modulus_base,hInput.base_base,hInput.arena⟩ hWWords hVWords
  refine ⟨ticks+1,callResult power 1 2 result,
    execute_call power 1 2 (NLABrentKungRawSaturationProgram.saturationProgram power)
      (by decide) rfl initial result hpc ticks hRun hHalt,rfl,
    hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,hWords,hDCount,hDWords,hDSpan,
    hBase,hSpan,hB,hMemory,hIndices,hReals,?_⟩
  have hBound : (ticks : ℝ) ≤ saturationClock power NW NV W.natDegree (computedDivisor W v).natDegree := hClock
  push_cast
  linarith

end NLABrentKungRawCommonZeroSaturationCall
end
