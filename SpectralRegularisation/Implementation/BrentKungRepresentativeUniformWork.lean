module

public import SpectralRegularisation.Implementation.BrentKungRepresentativeRateExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungRepresentativeUniform
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAExternalUniformMatrixBackend
 NLABrentKungRepresentativeProgram NLABrentKungRepresentativeSetup NLABrentKungRepresentativeExecution

/-- An exact rational matrix scheme and one finite program are chosen before
all runtime arrays. No backend/rank-gap hypothesis is exposed to callers.
The raw second factor is an ordinary input; its later Bezout interpretation
and general saturation/common-zero frontends remain separate. -/
theorem exists_fixed_representative_program :
 ∃ backend : UniformBackend, ∃ code : Program, ∃ γ C : ℝ,
   code=representativeProgram backend (2^7) ∧
   (backend.rank:ℝ)<(backend.radix:ℝ)^backend.exponent ∧
   (5/3:ℝ)≤γ ∧ γ<(169/100:ℝ) ∧ 0<C ∧
   ∀ (NP NQ e a b m B : ℕ) (p q M : Polynomial ℂ) (s : MachineState),
     0<e → a+2*NP≤B → b+2*NQ≤B → m+2*(e+1)≤B →
     p.degree<(NP : WithBot ℕ) → q.degree<(NQ : WithBot ℕ) → M.Monic → M.natDegree=e →
     s.pc=0 → Inputs NP NQ e a b m B s →
     (∀ i<NP,readComplex s.memory a i=p.coeff i) →
     (∀ i<NQ,readComplex s.memory b i=q.coeff i) →
     (∀ i<e+1,readComplex s.memory m i=M.coeff i) →
     ∃ ticks final,execute code ticks s=some final ∧ Halted code final ∧ final.pc=address backend (2^7) 4 ∧
       (ticks:ℝ)≤C*((Nat.clog 2 (NP+NQ+(e+1)):ℝ)+2)^2*((NP+NQ+(e+1):ℕ):ℝ)^γ ∧
       final.indices 0=e+1 ∧ final.indices 16=outputBase backend (2^7) NP NQ e B ∧
       final.indices 17=workspaceEnd backend (2^7) NP NQ e B ∧
       (∀ i<e+1,readComplex final.memory (outputBase backend (2^7) NP NQ e B) i=
         (NLABrentKungTraceExponentialAlgebra.characteristicFromTraces e M ((p*q)%M)).coeff i) ∧
       (∀ x,(x<B ∨ workspaceEnd backend (2^7) NP NQ e B≤x) → final.memory x=s.memory x) ∧
       (∀ r,25200≤r → final.indices r=s.indices r) ∧
       (∀ r,32≤r → final.registers r=s.registers r) := by
 obtain ⟨backend,hRankGap⟩ := NLABrentKungTraceBackend.exists_backend_with_rank_gap
 have hGamma := NLABrentKungBlockRuntime.projectionExponent_bounds backend
 refine ⟨backend,representativeProgram backend (2^7),NLABrentKungBlockRuntime.projectionExponent backend,
   NLABrentKungRepresentativeRuntime.clockConstant backend,rfl,hRankGap,hGamma.1,hGamma.2,
   NLABrentKungRepresentativeRuntime.clockConstant_positive backend,?_⟩
 intro NP NQ e a b m B p q M s he hA hB hModulus hp hq hM hDegree hpc hInputs hPWords hQWords hMWords
 exact NLABrentKungRepresentativeRateExecution.representativeProgram_with_rate backend NP NQ e a b m B
   he hA hB hModulus p q M hp hq hM hDegree s hpc hInputs hPWords hQWords hMWords

end NLABrentKungRepresentativeUniform
