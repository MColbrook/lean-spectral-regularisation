module

public import SpectralRegularisation.Implementation.BrentKungInverseRepresentativeRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungInverseRepresentativeUniform
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungInverseRepresentativeProgram NLABrentKungInverseRepresentativeSetup
  NLABrentKungInverseRepresentativeExecution NLABrentKungInverseRepresentativeCaller
  NLABrentKungInverseRepresentativeRuntime NLABrentKungTraceFunctional

/-- A finite rational scheme, one complete program, exponent and constants are
chosen before every runtime input. The program computes its Bezout inverse.
The modulus is a genuine positive-degree monic coprime input; the general
saturation, common-zero and resultant frontends remain separate. -/
theorem exists_fixed_inverse_representative_program :
    ∃ backend : NLAExternalUniformMatrixBackend.UniformBackend, ∃ code : Program, ∃ γ C : ℝ,
      code=inverseRepresentativeProgram backend 7 ∧
      (backend.rank : ℝ) < (backend.radix : ℝ)^backend.exponent ∧
      (5/3 : ℝ) ≤ γ ∧ γ < (169/100 : ℝ) ∧ 0 < C ∧
      ∀ (NP NV e a b m B : ℕ) (f v M : Polynomial ℂ) (s : MachineState),
        0 < e → f.degree < (NP : WithBot ℕ) → v.degree < (NV : WithBot ℕ) →
        M.Monic → M.natDegree=e → IsCoprime M v →
        a+2*NP ≤ B → b+2*NV ≤ B → m+2*(e+1) ≤ B →
        s.pc=0 → Inputs NP NV e a b m B s →
        (∀ i < NP,readComplex s.memory a i=f.coeff i) →
        (∀ i < NV,readComplex s.memory b i=v.coeff i) →
        (∀ i < e+1,readComplex s.memory m i=M.coeff i) →
        ∃ roots : Fin e → ℂ,M=rootPolynomial roots ∧ (∀ j,v.eval (roots j)≠0) ∧
        ∃ ticks final,execute code ticks s=some final ∧ Halted code final ∧
          final.pc=address backend 7 6 ∧ final.indices 0=e+1 ∧
          (∀ i < e+1,readComplex final.memory (final.indices 16) i=
            (rootPolynomial (fun j=>f.eval (roots j)/v.eval (roots j))).coeff i) ∧
          B ≤ final.indices 16 ∧ final.indices 16+2*(e+1) ≤ final.indices 17 ∧
          (∀ x,x < B ∨ final.indices 17 ≤ x → final.memory x=s.memory x) ∧
          (∀ i,26200 ≤ i → final.indices i=s.indices i) ∧
          (∀ i,70 ≤ i → final.registers i=s.registers i) ∧
          (ticks : ℝ) ≤ C*((Nat.clog 2 (rateSize NP NV e) : ℝ)+2)^3*(rateSize NP NV e : ℝ)^γ := by
  obtain ⟨backend,hGap⟩ := NLABrentKungTraceBackend.exists_backend_with_rank_gap
  have hGamma := NLABrentKungBlockRuntime.projectionExponent_bounds backend
  refine ⟨backend,inverseRepresentativeProgram backend 7,NLABrentKungBlockRuntime.projectionExponent backend,
    clockConstant backend,rfl,hGap,hGamma.1,hGamma.2,clockConstant_positive backend,?_⟩
  intro NP NV e a b m B f v M s he hf hv hM hDegree hCoprime ha hb hm hpc hInputs hFWords hVWords hMWords
  obtain ⟨roots,hRoots,hNonzero,ticks,final,hRun,hHalt,hPc,hCount,hWords,hBase,hSpan,hMemory,hIndices,hReals,hClock⟩ :=
    inverseRepresentativeProgram_correct backend 7 NP NV e a b m B (by decide) he f v M hf hv hM hDegree
      hCoprime ha hb hm s hpc hInputs hFWords hVWords hMWords
  exact ⟨roots,hRoots,hNonzero,ticks,final,hRun,hHalt,hPc,hCount,hWords,hBase,hSpan,hMemory,hIndices,hReals,
    hClock.trans (inverseClock_bound backend NP NV e he)⟩

theorem inverseRepresentativeProgram_in_caller_with_rate (before after : Program) (stop : Instruction)
    (backend : NLAExternalUniformMatrixBackend.UniformBackend)
    (NP NV e a b m B : ℕ) (he : 0  <  e)
    (f v M : Polynomial ℂ) (hf : f.degree  <  (NP : WithBot ℕ)) (hv : v.degree  <  (NV : WithBot ℕ))
    (hM : M.Monic) (hDegree : M.natDegree=e) (hCoprime : IsCoprime M v)
    (ha : a+2*NP  ≤  B) (hb : b+2*NV  ≤  B) (hm : m+2*(e+1)  ≤  B)
    (s : MachineState) (hpc : s.pc=before.length) (hInputs : Inputs NP NV e a b m B s)
    (hFWords : ∀ i  <  NP,readComplex s.memory a i=f.coeff i)
    (hVWords : ∀ i  <  NV,readComplex s.memory b i=v.coeff i)
    (hMWords : ∀ i  <  e+1,readComplex s.memory m i=M.coeff i) :
    ∃ roots : Fin e → ℂ,M=rootPolynomial roots ∧ (∀ j,v.eval (roots j)≠0) ∧
    ∃ ticks final,execute (embedProgram before (inverseRepresentativeProgram backend 7) after stop) ticks s=some final ∧
      (embedProgram before (inverseRepresentativeProgram backend 7) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address backend 7 6 ∧ final.indices 0=e+1 ∧
      (∀ i  <  e+1,readComplex final.memory (final.indices 16) i=
        (rootPolynomial (fun j=>f.eval (roots j)/v.eval (roots j))).coeff i) ∧
      B  ≤  final.indices 16 ∧ final.indices 16+2*(e+1)  ≤  final.indices 17 ∧
      (∀ x,x  <  B ∨ final.indices 17  ≤  x → final.memory x=s.memory x) ∧
      (∀ i,26200  ≤  i → final.indices i=s.indices i) ∧
      (∀ i,70  ≤  i → final.registers i=s.registers i) ∧
      (ticks : ℝ)  ≤  clockConstant backend*((Nat.clog 2 (rateSize NP NV e) : ℝ)+2)^3*
        (rateSize NP NV e : ℝ)^NLABrentKungBlockRuntime.projectionExponent backend := by
  obtain ⟨roots,hRoots,hNonzero,ticks,final,hRun,hStop,hPc,hCount,hWords,hBase,hSpan,hMemory,hIndices,hReals,hClock⟩ :=
    inverseRepresentativeProgram_in_caller before after stop backend 7 NP NV e a b m B (by decide) he
      f v M hf hv hM hDegree hCoprime ha hb hm s hpc hInputs hFWords hVWords hMWords
  exact ⟨roots,hRoots,hNonzero,ticks,final,hRun,hStop,hPc,hCount,hWords,hBase,hSpan,hMemory,hIndices,hReals,
    hClock.trans (inverseClock_bound backend NP NV e he)⟩

end NLABrentKungInverseRepresentativeUniform
end
