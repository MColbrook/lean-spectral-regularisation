module

public import SpectralRegularisation.Implementation.DiscriminantPadKernelWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLADiscriminantPaddedRoot
open DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend NLAPolynomialDegree
open NLADiscriminantPhaseLayout NLADiscriminantPadProgram

def paddedDiscriminantProgram (backend : UniformBackend) : Program := paddedKernel (actualLayout backend)

theorem program_eq (backend : UniformBackend) : paddedDiscriminantProgram backend=paddedKernel (actualLayout backend) := rfl

theorem paddedDiscriminantProgram_correct (backend : UniformBackend) (n ps qs B : ℕ)
    (p q : Polynomial ℂ) (hMonic : p.Monic) (hSep : p.Separable) (hDegree : p.natDegree=n)
    (hStrict : q.natDegree<n) (s : MachineState) (hp : s.pc=0)
    (hInput : NLABrentKungDiscriminantSetup.Inputs n ps qs B s) (hn : s.indices 40500=n)
    (hPBefore : ps+2*(n+1) ≤ B) (hQBefore : qs+2*(n+1) ≤ B)
    (hPWords : ∀ i<n+1,readComplex s.memory ps i=p.coeff i)
    (hQWords : ∀ i<n+1,readComplex s.memory qs i=q.coeff i) :
    ∃ (g : Polynomial ℂ) (scale : ℂ) (ticks : ℕ) (f : MachineState),scale≠0 ∧ (∀ t,(p-Polynomial.C t*q).discr=scale*g.eval t) ∧
      execute (paddedDiscriminantProgram backend) ticks s=some f ∧ Halted (paddedDiscriminantProgram backend) f ∧
      f.pc=(actualLayout backend).size+57 ∧ f.indices 0=2*n+1 ∧
      0<f.indices 0 ∧ f.indices 0 ≤ 4*n+3 ∧
      B ≤ f.indices 16 ∧ f.indices 16+2*f.indices 0=f.indices 17 ∧
      g.degree<(f.indices 0:WithBot ℕ) ∧
      (∀ i<f.indices 0,readComplex f.memory (f.indices 16) i=g.coeff i) ∧
      g.eval 0≠0 ∧ g.natDegree ≤ 2*n-2 ∧
      (∀ x : ℕ,x<B ∨ f.indices 17 ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,34600 ≤ i → f.indices i=s.indices i) ∧ (∀ i : ℕ,70 ≤ i → f.registers i=s.registers i) ∧
      (ticks:ℝ) ≤ NLABrentKungDiscriminantRuntime.clockConstant backend*
        NLABrentKungGeneralRuntime.majorant backend (NLABrentKungDiscriminantRuntime.rateSize n)+38*n+63 := by
  let layout:=actualLayout backend
  obtain ⟨g,scale,tg,u,hScale,hIdentity,heG,hsG,hpc,hKpos,hKbound,hBase,hEnd,hGdegree,hWords,hGzero,hSharp,hmG,hiG,hrG,htG⟩:=
    NLABrentKungDiscriminantCaller.discriminantProgram_in_caller []
      (preparation layout++chooseCount layout++padding layout++finishBlock layout) (kernelStop layout)
      backend n ps qs B p q hMonic hSep hDegree (by simpa only [hDegree] using hStrict)
      s (by simpa using hp) hInput hPBefore hQBefore hPWords hQWords
  obtain ⟨t,f,he,hh,hpf,ht,hCount,hBefore,hF,hDegreeF,hWordsF,hm,hi,hr⟩:=
    NLADiscriminantPadKernel.kernel_after_run layout n (u.indices 0) (u.indices 16) (u.indices 17) B g
      s u tg (NLABrentKungDiscriminantRuntime.clockConstant backend*
        NLABrentKungGeneralRuntime.majorant backend (NLABrentKungDiscriminantRuntime.rateSize n))
      heG hsG hKpos hGdegree hSharp hBase hEnd hn rfl rfl rfl hWords hmG hiG hrG htG
  rw [←program_eq] at he hh
  exact ⟨g,scale,t,f,hScale,hIdentity,he,hh,hpf,hCount,by omega,by omega,hBefore,hF,hDegreeF,hWordsF,hGzero,hSharp,hm,hi,hr,ht⟩

end NLADiscriminantPaddedRoot
