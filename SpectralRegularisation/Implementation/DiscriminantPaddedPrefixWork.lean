module

public import SpectralRegularisation.Implementation.DiscriminantPaddedCallerWork
public import SpectralRegularisation.Implementation.DiscriminantPhasePrefixCountWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLADiscriminantPaddedPrefix
open DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend NLAPolynomialDegree
open NLADiscriminantPhaseLayout NLADiscriminantPadKernel NLAExponentialWeightCoefficientProgram

def phaseLayout (backend : UniformBackend) : Layout := paddedLayout (actualLayout backend)

def paddedPhaseProgram (backend : UniformBackend) (k : ℕ) : Program := layoutProgram (phaseLayout backend) k

def gClock (backend : UniformBackend) (n : ℕ) : ℝ :=
  NLABrentKungDiscriminantRuntime.clockConstant backend*
    NLABrentKungGeneralRuntime.majorant backend (NLABrentKungDiscriminantRuntime.rateSize n)+38*n+63

theorem prefix_correct (backend : UniformBackend) (k n ps qs B : ℕ) (p q : Polynomial ℂ)
    (hMonic : p.Monic) (hSep : p.Separable) (hDegree : p.natDegree=n) (hStrict : q.natDegree<n)
    (s : MachineState) (hp : s.pc=0) (hInput : NLABrentKungDiscriminantSetup.Inputs n ps qs B s)
    (hn : s.indices 40500=n)
    (hPBefore : ps+2*(n+1) ≤ B) (hQBefore : qs+2*(n+1) ≤ B)
    (hPWords : ∀ i<n+1,readComplex s.memory ps i=p.coeff i)
    (hQWords : ∀ i<n+1,readComplex s.memory qs i=q.coeff i) :
    ∃ (g : Polynomial ℂ) (scale : ℂ) (gs F ticks : ℕ) (v : MachineState),
      NLADiscriminantPhaseLayoutPrefix.PrefixOutput (phaseLayout backend) (gClock backend n)
        k n B (2*n+1) gs F ticks p q g scale s v := by
  let layout:=phaseLayout backend
  let initial:=NLADiscriminantPhaseLayoutSetup.cacheState s
  have hInput0 : NLABrentKungDiscriminantSetup.Inputs n ps qs B initial :=
    ⟨hInput.degreeValue,hInput.pSource,hInput.qSource,hInput.arena⟩
  obtain ⟨g,scale,tg,u,hScale,hIdentity,heG,hsG,hpu,hCount,hKpos,hKbound,hBase,hGEnd,hGdegree,hGWords,hGzero,hGsharp,hmG,hiG,hrG,htG⟩:=
    NLADiscriminantPaddedRoot.paddedDiscriminantProgram_in_caller cachePrefix
      (setupBlock layout++restoreTail layout++phaseTail layout k) (gStop layout)
      backend n ps qs B p q hMonic hSep hDegree hStrict initial rfl hInput0 hn
      hPBefore hQBefore hPWords hQWords
  have hKernel : layout.kernel=NLADiscriminantPaddedRoot.paddedDiscriminantProgram backend := rfl
  rw [←hKernel] at heG hsG
  obtain ⟨K,gs,F,t,v,H,hK⟩:=NLADiscriminantPhaseLayoutPrefix.prefix_after_kernel_with_count layout
    (gClock backend n) k n B p q g scale s u tg hp heG hsG hScale hIdentity hKpos hKbound hBase
    (by omega) hGdegree hGWords hGzero hGsharp hmG hiG hrG htG
  have hKP : K=2*n+1:=hK.trans hCount
  rw [hKP] at H
  exact ⟨g,scale,gs,F,t,v,H⟩

end NLADiscriminantPaddedPrefix
