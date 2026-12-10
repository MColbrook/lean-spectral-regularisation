module

public import SpectralRegularisation.Implementation.BrentKungGeneralUniformWork
public import SpectralRegularisation.Implementation.BrentKungGeneralOutputWork

@[expose] public section

noncomputable section
namespace NLABrentKungGeneralRateCaller
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungGeneralProgram NLABrentKungGeneralSetup NLABrentKungGeneralExecution NLABrentKungGeneralRuntime
  NLABrentKungRawSaturationAlgebra NLABrentKungTraceFunctional

theorem generalProgram_in_caller_seven_with_rate (before after : Program) (stop : Instruction) (backend : UniformBackend) (NW NV NF wbase vbase fbase B : ℕ)
    (W v f : Polynomial ℂ) (hW : W ≠ 0)
    (hWSupport : W.degree<(NW : WithBot ℕ)) (hVSupport : v.degree<(NV : WithBot ℕ))
    (hFSupport : f.degree<(NF : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B) (hFBefore : fbase+2*NF ≤ B)
    (initial : MachineState) (hpc : initial.pc=before.length) (hInput : Inputs NW NV NF wbase vbase fbase B initial)
    (hWWords : ∀ i<NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i<NV,readComplex initial.memory vbase i=v.coeff i)
    (hFWords : ∀ i<NF,readComplex initial.memory fbase i=f.coeff i) :
    let M:=computedModulus W v
    let D:=computedDivisor W v
    ∃ roots : Fin M.natDegree → ℂ,M=rootPolynomial roots ∧ (∀ j,v.eval (roots j) ≠ 0) ∧
    ∃ ticks final,execute (embedProgram before (generalProgram backend 7) after stop) ticks initial=some final ∧
      (embedProgram before (generalProgram backend 7) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address backend 7 8 ∧
      final.indices 0=outputCount W f v M.natDegree ∧
      (∀ i<outputCount W f v M.natDegree,
        readComplex final.memory (final.indices 16) i=(outputPolynomial W f v roots).coeff i) ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(outputCount W f v M.natDegree) ≤ final.indices 17 ∧
      (∀ x,x<B ∨ final.indices 17 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,30100 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ clockConstant backend*majorant backend (rateSize NW NV NF W.natDegree) := by
  obtain ⟨roots,hRoots,hNonzero,ticks,final,hRun,hStop,hPc,hCount,hWords,hBase,hSpan,hMemory,hIndices,hReals,hClock⟩:=
    NLABrentKungGeneralCaller.generalProgram_in_caller before after stop backend 7 NW NV NF wbase vbase fbase B
      (by decide) W v f hW hWSupport hVSupport hFSupport hWBefore hVBefore hFBefore initial hpc hInput hWWords hVWords hFWords
  have hCountW : W.natDegree+1 ≤ NW :=
    Nat.succ_le_of_lt ((natDegree_lt_iff_degree_lt hW).mpr hWSupport)
  have hDegrees:=computed_degrees W v hW
  have hBound:=generalClock_bound backend NW NV NF W.natDegree
    (computedDivisor W v).natDegree (computedModulus W v).natDegree hCountW (by omega) (by omega)
  exact ⟨roots,hRoots,hNonzero,ticks,final,hRun,hStop,hPc,hCount,hWords,hBase,hSpan,hMemory,hIndices,hReals,hClock.trans hBound⟩

theorem exists_fixed_general_caller_program :
    ∃ backend : UniformBackend, ∃ code : Program, ∃ γ C : ℝ,
      code=generalProgram backend 7 ∧ (backend.rank : ℝ)<(backend.radix : ℝ)^backend.exponent ∧
      (5/3 : ℝ) ≤ γ ∧ γ<(169/100 : ℝ) ∧ 0<C ∧
      ∀ (before after : Program) (stop : Instruction) (NW NV NF wbase vbase fbase B : ℕ)
    (W v f : Polynomial ℂ) (hW : W ≠ 0)
    (hWSupport : W.degree<(NW : WithBot ℕ)) (hVSupport : v.degree<(NV : WithBot ℕ))
    (hFSupport : f.degree<(NF : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B) (hFBefore : fbase+2*NF ≤ B)
    (initial : MachineState) (hpc : initial.pc=before.length) (hInput : Inputs NW NV NF wbase vbase fbase B initial)
    (hWWords : ∀ i<NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i<NV,readComplex initial.memory vbase i=v.coeff i)
    (hFWords : ∀ i<NF,readComplex initial.memory fbase i=f.coeff i),
    let M:=computedModulus W v
    let D:=computedDivisor W v
    ∃ roots : Fin M.natDegree → ℂ,M=rootPolynomial roots ∧ (∀ j,v.eval (roots j) ≠ 0) ∧
    ∃ ticks final,execute (embedProgram before code after stop) ticks initial=some final ∧
      (embedProgram before code after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address backend 7 8 ∧
      final.indices 0=outputCount W f v M.natDegree ∧
      (∀ i<outputCount W f v M.natDegree,
        readComplex final.memory (final.indices 16) i=(outputPolynomial W f v roots).coeff i) ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(outputCount W f v M.natDegree) ≤ final.indices 17 ∧
      (∀ x,x<B ∨ final.indices 17 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,30100 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ C*((Nat.clog 2 (rateSize NW NV NF W.natDegree) : ℝ)+2)^3*
        (rateSize NW NV NF W.natDegree : ℝ)^γ := by
  obtain ⟨backend,hGap⟩:=NLABrentKungTraceBackend.exists_backend_with_rank_gap
  have hGamma:=NLABrentKungBlockRuntime.projectionExponent_bounds backend
  refine ⟨backend,generalProgram backend 7,NLABrentKungBlockRuntime.projectionExponent backend,
    clockConstant backend,rfl,hGap,hGamma.1,hGamma.2,clockConstant_positive backend,?_⟩
  intro before after stop NW NV NF wbase vbase fbase B W v f hW hWSupport hVSupport hFSupport hWBefore hVBefore hFBefore
    initial hpc hInput hWWords hVWords hFWords
  simpa only [majorant,mul_assoc] using generalProgram_in_caller_seven_with_rate before after stop backend NW NV NF wbase vbase fbase B W v f hW
    hWSupport hVSupport hFSupport hWBefore hVBefore hFBefore initial hpc hInput hWWords hVWords hFWords

end NLABrentKungGeneralRateCaller
end
