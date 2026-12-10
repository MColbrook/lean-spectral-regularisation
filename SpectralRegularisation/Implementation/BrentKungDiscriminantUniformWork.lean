module

public import SpectralRegularisation.Implementation.BrentKungDiscriminantCallerWork

@[expose] public section
noncomputable section
namespace NLABrentKungDiscriminantUniform
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungDiscriminantProgram NLABrentKungDiscriminantSetup

/-- One finite rational matrix scheme, selected analysis exponent, complete
code and positive clock constant precede every runtime polynomial, count,
address and caller. The matrix witness is the existing checked existence
theorem, reused without new credit; it is not a runtime backend promise. -/
theorem exists_fixed_discriminant_program :
 ∃ backend : UniformBackend,∃ code : Program,∃ ω K : ℝ,
 code=discriminantProgram backend 7 ∧ ω=NLABrentKungBlockRuntime.analysisExponent backend ∧
 (backend.rank:ℝ)<(backend.radix:ℝ)^backend.exponent ∧
 (7/3:ℝ)≤ω ∧ ω<(119/50:ℝ) ∧ 0<K ∧
 ∀ (before after : Program) (stop : Instruction) (n psrc qsrc B : ℕ)
 (p q : Polynomial ℂ) (hp : p.Monic) (hsep : p.Separable) (hDegree : p.natDegree=n)
 (hStrict : q.natDegree<p.natDegree)
 (initial : MachineState) (hpc : initial.pc=before.length) (inputs : Inputs n psrc qsrc B initial)
 (hPBefore : psrc+2*(n+1)≤B) (hQBefore : qsrc+2*(n+1)≤B)
 (hPWords : ∀ i<n+1,readComplex initial.memory psrc i=p.coeff i)
 (hQWords : ∀ i<n+1,readComplex initial.memory qsrc i=q.coeff i),
 ∃ (g : Polynomial ℂ) (c : ℂ) (ticks : ℕ) (final : MachineState),c≠0 ∧
 (∀ t,(p-C t*q).discr=c*g.eval t) ∧
 execute (embedProgram before code after stop) ticks initial=some final ∧
 (embedProgram before code after stop)[final.pc]?=some stop ∧
 final.pc=before.length+address backend 7 20 ∧
 0<final.indices 0 ∧ final.indices 0≤4*n+3 ∧
 B≤final.indices 16 ∧ final.indices 16+2*final.indices 0≤final.indices 17 ∧
 g.degree<(final.indices 0:WithBot ℕ) ∧
 (∀ i<final.indices 0,readComplex final.memory (final.indices 16) i=g.coeff i) ∧
 g.eval 0≠0 ∧ g.natDegree≤2*n-2 ∧
 (∀ x,x<B ∨ final.indices 17≤x → final.memory x=initial.memory x) ∧
 (∀ r,34600≤r → final.indices r=initial.indices r) ∧
 (∀ r,70≤r → final.registers r=initial.registers r) ∧
 (ticks:ℝ)≤K*((Nat.clog 2 (NLABrentKungDiscriminantRuntime.rateSize n):ℝ)+2)^3*
   (NLABrentKungDiscriminantRuntime.rateSize n:ℝ)^((1+ω)/2) := by
 obtain ⟨backend,hGap⟩:=NLABrentKungTraceBackend.exists_backend_with_rank_gap
 have hOmega:=NLABrentKungBlockRuntime.analysisExponent_bounds backend
 refine ⟨backend,discriminantProgram backend 7,NLABrentKungBlockRuntime.analysisExponent backend,
   NLABrentKungDiscriminantRuntime.clockConstant backend,rfl,rfl,hGap,hOmega.1,hOmega.2,
   NLABrentKungDiscriminantRuntime.clockConstant_positive backend,?_⟩
 intro before after stop n psrc qsrc B p q hp hsep hDegree hStrict initial hpc inputs hPBefore hQBefore hPWords hQWords
 simpa only [NLABrentKungGeneralRuntime.majorant,NLABrentKungBlockRuntime.projectionExponent,mul_assoc] using
   NLABrentKungDiscriminantCaller.discriminantProgram_in_caller before after stop backend n psrc qsrc B p q hp hsep
     hDegree hStrict initial hpc inputs hPBefore hQBefore hPWords hQWords

end NLABrentKungDiscriminantUniform
