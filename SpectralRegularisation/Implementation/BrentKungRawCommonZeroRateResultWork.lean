module

public import SpectralRegularisation.Implementation.BrentKungRawCommonZeroRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawCommonZeroRateResult
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungRawCommonZeroProgram NLABrentKungRawCommonZeroSetup NLABrentKungRawCommonZeroRuntime
  NLABrentKungRawSaturationAlgebra NLABrentKungCommonZeroAlgebra

theorem rawCommonZeroProgram_seven (NW NV NF wbase vbase fbase B : ℕ)
    (W v f : Polynomial ℂ) (hW : W≠0) (hWSupport : W.degree < (NW : WithBot ℕ))
    (hVSupport : v.degree < (NV : WithBot ℕ)) (hFSupport : f.degree < (NF : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B) (hFBefore : fbase+2*NF ≤ B)
    (initial : MachineState) (hpc : initial.pc=0) (hInput : Inputs NW NV NF wbase vbase fbase B initial)
    (hWWords : ∀ i < NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i < NV,readComplex initial.memory vbase i=v.coeff i)
    (hFWords : ∀ i < NF,readComplex initial.memory fbase i=f.coeff i) :
    let M:=computedModulus W v
    let D:=computedDivisor W v
    ∃ ticks final,execute (rawCommonZeroProgram 7) ticks initial=some final ∧
      Halted (rawCommonZeroProgram 7) final ∧ final.pc=address 7 5 ∧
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
      (ticks : ℝ) ≤ clockConstant*majorant (rateSize NW NV NF W.natDegree) := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,hFlag,
      hYes,hNo,hWords,hDCount,hDWords,hDSpan,hBase,hSpan,hB,hMemory,hIndices,hReals,hClock⟩ :=
    NLABrentKungRawCommonZeroExecution.rawCommonZeroProgram_correct 7 NW NV NF wbase vbase fbase B (by decide)
      W v f hW hWSupport hVSupport hFSupport hWBefore hVBefore hFBefore initial hpc hInput hWWords hVWords hFWords
  have hCountW : W.natDegree+1 ≤ NW :=
    Nat.succ_le_of_lt ((natDegree_lt_iff_degree_lt hW).mpr hWSupport)
  have hDegrees:=computed_degrees W v hW
  have hBound:=rawCommonClock_bound NW NV NF W.natDegree (computedDivisor W v).natDegree hCountW (by omega)
  exact ⟨ticks,final,hRun,hHalt,hPc,hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,hFlag,
    hYes,hNo,hWords,hDCount,hDWords,hDSpan,hBase,hSpan,hB,hMemory,hIndices,hReals,hClock.trans hBound⟩

theorem rawCommonZeroProgram_in_caller_seven (before after : Program) (stop : Instruction) (NW NV NF wbase vbase fbase B : ℕ)
    (W v f : Polynomial ℂ) (hW : W≠0) (hWSupport : W.degree < (NW : WithBot ℕ))
    (hVSupport : v.degree < (NV : WithBot ℕ)) (hFSupport : f.degree < (NF : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B) (hFBefore : fbase+2*NF ≤ B)
    (initial : MachineState) (hpc : initial.pc=before.length) (hInput : Inputs NW NV NF wbase vbase fbase B initial)
    (hWWords : ∀ i < NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i < NV,readComplex initial.memory vbase i=v.coeff i)
    (hFWords : ∀ i < NF,readComplex initial.memory fbase i=f.coeff i) :
    let M:=computedModulus W v
    let D:=computedDivisor W v
    ∃ ticks final,execute (embedProgram before (rawCommonZeroProgram 7) after stop) ticks initial=some final ∧
      (embedProgram before (rawCommonZeroProgram 7) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address 7 5 ∧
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
      (ticks : ℝ) ≤ clockConstant*majorant (rateSize NW NV NF W.natDegree) := by
  obtain ⟨ticks,final,hRun,hStop,hPc,hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,hFlag,
      hYes,hNo,hWords,hDCount,hDWords,hDSpan,hBase,hSpan,hB,hMemory,hIndices,hReals,hClock⟩ :=
    NLABrentKungRawCommonZeroCaller.rawCommonZeroProgram_in_caller before after stop 7 NW NV NF wbase vbase fbase B (by decide)
      W v f hW hWSupport hVSupport hFSupport hWBefore hVBefore hFBefore initial hpc hInput hWWords hVWords hFWords
  have hCountW : W.natDegree+1 ≤ NW :=
    Nat.succ_le_of_lt ((natDegree_lt_iff_degree_lt hW).mpr hWSupport)
  have hDegrees:=computed_degrees W v hW
  have hBound:=rawCommonClock_bound NW NV NF W.natDegree (computedDivisor W v).natDegree hCountW (by omega)
  exact ⟨ticks,final,hRun,hStop,hPc,hMonic,hCoprime,hDMonic,hFactor,hCount,hDegree,hDegreeLe,hFlag,
    hYes,hNo,hWords,hDCount,hDWords,hDSpan,hBase,hSpan,hB,hMemory,hIndices,hReals,hClock.trans hBound⟩

end NLABrentKungRawCommonZeroRateResult
end
