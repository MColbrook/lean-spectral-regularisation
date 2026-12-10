module

public import SpectralRegularisation.Implementation.BrentKungRawSaturationSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawSaturationPowerCall
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungRawSaturationProgram NLABrentKungRawPowerGeometry

/-- The linked program discovers degree, normalizes W and executes the
original-degree saturation power from ordinary raw W/v arrays. -/
theorem power_trace (power NW NV wbase vbase B : ℕ) (hk : 2 ≤ 2^power)
    (W v : Polynomial ℂ) (hW : W≠0) (hWSupport : W.degree < (NW : WithBot ℕ))
    (hVSupport : v.degree < (NV : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B)
    (initial : MachineState) (hpc : initial.pc=address power 1)
    (hInput : NLABrentKungRawPowerData.Inputs NW NV wbase vbase B initial)
    (hWWords : ∀ i < NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i < NV,readComplex initial.memory vbase i=v.coeff i) :
    ∃ ticks final,execute (saturationProgram power) ticks initial=some final ∧
      final.pc=address power 2 ∧ final.indices 0=W.natDegree ∧
      final.indices 16=powerArena (2^power) NW NV W.natDegree B ∧
      final.indices 17=workspaceEnd (2^power) NW NV W.natDegree B ∧
      final.indices 18=B ∧ final.indices 19=W.natDegree+1 ∧
      (∀ i < W.natDegree+1,readComplex final.memory B i=(normalizedModulus W).coeff i) ∧
      (∀ i < W.natDegree,readComplex final.memory (powerArena (2^power) NW NV W.natDegree B) i=
        (v^(W.natDegree+1)%normalizedModulus W).coeff i) ∧
      (∀ x,x < B ∨ workspaceEnd (2^power) NW NV W.natDegree B ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,23200 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,32 ≤ i → final.registers i=initial.registers i) ∧
      ticks ≤ NLABrentKungRawPowerRuntime.rawClock (2^power) NW NV W.natDegree+1 := by
  obtain ⟨ticks,result,hr,hh,hPc,hDegree,hBase,hEnd,hMB,hCount,hMonic,hDegreeN,
      hModulus,hWords,hMemory,hIndices,hReals,hClock⟩:=
    NLABrentKungRawPowerExecution.rawPowerProgram_correct (2^power) NW NV wbase vbase B hk W v hW
      hWSupport hVSupport hWBefore hVBefore {initial with pc:=0} rfl
      ⟨hInput.modulusCount,hInput.baseCount,hInput.modulusSource,hInput.baseSource,hInput.arena⟩ hWWords hVWords
  refine ⟨ticks+1,callResult power 1 2 result,
    execute_call power 1 2 (NLABrentKungRawPowerProgram.rawPowerProgram (2^power)) (by decide) rfl
      initial result hpc ticks hr hh,rfl,hDegree,hBase,hEnd,hMB,hCount,hModulus,hWords,hMemory,hIndices,hReals,?_⟩
  dsimp only [NLABrentKungRawPowerRuntime.rawClock]
  omega

end NLABrentKungRawSaturationPowerCall
end
