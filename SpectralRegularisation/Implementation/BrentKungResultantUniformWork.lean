module

public import SpectralRegularisation.Implementation.BrentKungResultantCallerWork

@[expose] public section

noncomputable section
namespace NLABrentKungResultantUniform
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungGeneralProgram NLABrentKungGeneralSetup NLABrentKungGeneralRuntime

/-- The finite rational backend, literal selected matrix-analysis exponent,
constant and complete code are chosen before every runtime polynomial/count,
address, nominal resultant degree and caller. The scalar is proved nonzero
and independent of the parameter; no scalar, factor or root table is input. -/
theorem exists_fixed_resultant_program :
    ∃ backend : UniformBackend, ∃ code : Program, ∃ ω C : ℝ,
      code=generalProgram backend 7 ∧ ω=NLABrentKungBlockRuntime.analysisExponent backend ∧
      (backend.rank : ℝ)<(backend.radix : ℝ)^backend.exponent ∧
      (7/3 : ℝ) ≤ ω ∧ ω<(119/50 : ℝ) ∧ 0<C ∧
      ∀ (before after : Program) (stop : Instruction) (NW NV NF wbase vbase fbase B : ℕ)
    (W v f : Polynomial ℂ) (hW : W ≠ 0) (n : ℕ) (hfNominal : f.natDegree ≤ n) (hvNominal : v.natDegree ≤ n)
    (hWSupport : W.degree<(NW : WithBot ℕ)) (hVSupport : v.degree<(NV : WithBot ℕ))
    (hFSupport : f.degree<(NF : WithBot ℕ))
    (hWBefore : wbase+2*NW ≤ B) (hVBefore : vbase+2*NV ≤ B) (hFBefore : fbase+2*NF ≤ B)
    (initial : MachineState) (hpc : initial.pc=before.length) (hInput : Inputs NW NV NF wbase vbase fbase B initial)
    (hWWords : ∀ i<NW,readComplex initial.memory wbase i=W.coeff i)
    (hVWords : ∀ i<NV,readComplex initial.memory vbase i=v.coeff i)
    (hFWords : ∀ i<NF,readComplex initial.memory fbase i=f.coeff i),
    ∃ (g : Polynomial ℂ) (cScale : ℂ) (ticks : ℕ) (final : MachineState),cScale ≠ 0 ∧
      (∀ t : ℂ,W.resultant (f-Polynomial.C t*v) W.natDegree n=cScale*g.eval t) ∧
      execute (embedProgram before code after stop) ticks initial=some final ∧
      (embedProgram before code after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address backend 7 8 ∧ 0<final.indices 0 ∧ final.indices 0 ≤ W.natDegree+1 ∧
      g.degree<(final.indices 0 : WithBot ℕ) ∧
      (∀ i<final.indices 0,readComplex final.memory (final.indices 16) i=g.coeff i) ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(final.indices 0) ≤ final.indices 17 ∧
      (∀ x,x<B ∨ final.indices 17 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,30100 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ C*((Nat.clog 2 (rateSize NW NV NF W.natDegree) : ℝ)+2)^3*
        (rateSize NW NV NF W.natDegree : ℝ)^((1+ω)/2) := by
  obtain ⟨backend,hGap⟩:=NLABrentKungTraceBackend.exists_backend_with_rank_gap
  have hOmega:=NLABrentKungBlockRuntime.analysisExponent_bounds backend
  refine ⟨backend,generalProgram backend 7,NLABrentKungBlockRuntime.analysisExponent backend,
    clockConstant backend,rfl,rfl,hGap,hOmega.1,hOmega.2,clockConstant_positive backend,?_⟩
  intro before after stop NW NV NF wbase vbase fbase B W v f hW n hfNominal hvNominal hWSupport hVSupport hFSupport
    hWBefore hVBefore hFBefore initial hpc hInput hWWords hVWords hFWords
  simpa only [majorant,NLABrentKungBlockRuntime.projectionExponent,mul_assoc] using
    NLABrentKungResultantCaller.resultantProgram_in_caller_seven before after stop backend NW NV NF wbase vbase fbase B
      W v f hW n hfNominal hvNominal hWSupport hVSupport hFSupport hWBefore hVBefore hFBefore
      initial hpc hInput hWWords hVWords hFWords

end NLABrentKungResultantUniform
end
