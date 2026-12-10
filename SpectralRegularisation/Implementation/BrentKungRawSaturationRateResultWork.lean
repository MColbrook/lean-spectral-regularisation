module

public import SpectralRegularisation.Implementation.BrentKungRawSaturationRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawSaturationRateResult
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungRawSaturationProgram NLABrentKungRawSaturationSetup
  NLABrentKungRawSaturationAlgebra NLABrentKungRawSaturationRuntime

/-- One fixed program computes the complete raw saturation with its derived
8/7 clock, retaining the removed divisor for the common-zero decision. -/
theorem saturationProgram_seven (NW NV wbase vbase B : ℕ)
    (W v : Polynomial ℂ) (hW : W≠0) (hWSupport : W.degree < (NW : WithBot ℕ))
    (hVSupport : v.degree < (NV : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B)
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs NW NV wbase vbase B initial)
    (hWWords : ∀ i < NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i < NV,readComplex initial.memory vbase i=v.coeff i) :
    let M:=computedModulus W v
    let D:=computedDivisor W v
    ∃ ticks final,execute (saturationProgram 7) ticks initial=some final ∧
      Halted (saturationProgram 7) final ∧ final.pc=address 7 9 ∧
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
      (ticks : ℝ) ≤ clockConstant*((Nat.clog 2 (rateSize NW NV W.natDegree) : ℝ)+2)^3*
        (rateSize NW NV W.natDegree : ℝ)^(8/7 : ℝ) := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,
      hWords,hDCount,hDWords,hDSpan,hBase,hSpan,hB,hMemory,hIndices,hReals,hClock⟩ :=
    NLABrentKungRawSaturationExecution.saturationProgram_correct 7 NW NV wbase vbase B (by decide)
      W v hW hWSupport hVSupport hWBefore hVBefore initial hpc hInput hWWords hVWords
  have hCountW : W.natDegree+1 ≤ NW :=
    Nat.succ_le_of_lt ((natDegree_lt_iff_degree_lt hW).mpr hWSupport)
  have hDegrees:=NLABrentKungRawSaturationAlgebra.computed_degrees W v hW
  have hClockBound:=saturationClock_bound NW NV W.natDegree (computedDivisor W v).natDegree hCountW (by omega)
  exact ⟨ticks,final,hRun,hHalt,hPc,hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,
    hWords,hDCount,hDWords,hDSpan,hBase,hSpan,hB,hMemory,hIndices,hReals,hClock.trans hClockBound⟩

theorem saturationProgram_in_caller_seven (before after : Program) (stop : Instruction)
    (NW NV wbase vbase B : ℕ)
    (W v : Polynomial ℂ) (hW : W≠0) (hWSupport : W.degree < (NW : WithBot ℕ))
    (hVSupport : v.degree < (NV : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B)
    (s : MachineState) (hpc : s.pc=before.length) (hInput : Inputs NW NV wbase vbase B s)
    (hWWords : ∀ i < NW,readComplex s.memory wbase i=W.coeff i)
    (hVWords : ∀ i < NV,readComplex s.memory vbase i=v.coeff i) :
    let M:=computedModulus W v
    let D:=computedDivisor W v
    ∃ ticks final,execute (embedProgram before (saturationProgram 7) after stop) ticks s=some final ∧
      (embedProgram before (saturationProgram 7) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address 7 9 ∧
      M.Monic ∧ IsCoprime M v ∧ D.Monic ∧ D*M=NLABrentKungRawPowerGeometry.normalizedModulus W ∧
      final.indices 0=M.natDegree+1 ∧ final.indices 1=M.natDegree ∧ M.natDegree ≤ W.natDegree ∧
      (∀ i < M.natDegree+1,readComplex final.memory (final.indices 16) i=M.coeff i) ∧
      final.indices 27105=D.natDegree+1 ∧
      (∀ i < D.natDegree+1,readComplex final.memory (final.indices 27106) i=D.coeff i) ∧
      final.indices 27106+2*(D.natDegree+1) ≤ final.indices 16 ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(M.natDegree+1) ≤ final.indices 17 ∧ final.indices 18=B ∧
      (∀ x,x < B ∨ final.indices 17 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,27200 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=s.registers i) ∧
      (ticks : ℝ) ≤ clockConstant*((Nat.clog 2 (rateSize NW NV W.natDegree) : ℝ)+2)^3*
        (rateSize NW NV W.natDegree : ℝ)^(8/7 : ℝ) := by
  obtain ⟨ticks,final,hRun,hStop,hPc,hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,
      hWords,hDCount,hDWords,hDSpan,hBase,hSpan,hB,hMemory,hIndices,hReals,hClock⟩ :=
    NLABrentKungRawSaturationCaller.saturationProgram_in_caller before after stop 7 NW NV wbase vbase B (by decide)
      W v hW hWSupport hVSupport hWBefore hVBefore s hpc hInput hWWords hVWords
  have hCountW : W.natDegree+1 ≤ NW :=
    Nat.succ_le_of_lt ((natDegree_lt_iff_degree_lt hW).mpr hWSupport)
  have hDegrees:=NLABrentKungRawSaturationAlgebra.computed_degrees W v hW
  have hClockBound:=saturationClock_bound NW NV W.natDegree (computedDivisor W v).natDegree hCountW (by omega)
  exact ⟨ticks,final,hRun,hStop,hPc,hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,
    hWords,hDCount,hDWords,hDSpan,hBase,hSpan,hB,hMemory,hIndices,hReals,hClock.trans hClockBound⟩

end NLABrentKungRawSaturationRateResult
end
