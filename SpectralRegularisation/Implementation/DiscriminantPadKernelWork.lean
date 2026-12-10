module

public import SpectralRegularisation.Implementation.DiscriminantPadSuffixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLADiscriminantPadKernel
open DeterministicSpectralRegularisation NLADiscriminantPhaseLayout NLAPolynomialDegree
open NLADiscriminantPadProgram

def paddedLayout (layout : Layout) : Layout :=
  ⟨paddedKernel layout,layout.size+58,paddedKernel_length layout⟩

theorem kernel_after_run (layout : Layout) (n K gs F B : ℕ) (g : Polynomial ℂ)
    (s u : MachineState) (tg : ℕ) (gClock : ℝ)
    (heG : execute (embedProgram [] layout.kernel
      (preparation layout++chooseCount layout++padding layout++finishBlock layout) (kernelStop layout)) tg s=some u)
    (hsG : (embedProgram [] layout.kernel
      (preparation layout++chooseCount layout++padding layout++finishBlock layout) (kernelStop layout))[u.pc]?=some (kernelStop layout))
    (hKpos : 0<K) (hDegree : g.degree<(K:WithBot ℕ)) (hSharp : g.natDegree ≤ 2*n-2)
    (hBase : B ≤ gs) (hBefore : gs+2*K ≤ F)
    (hn : s.indices 40500=n) (hK : u.indices 0=K) (hGS : u.indices 16=gs) (hF : u.indices 17=F)
    (hWords : ∀ i<K,readComplex u.memory gs i=g.coeff i)
    (hmG : ∀ x : ℕ,x<B ∨ F ≤ x → u.memory x=s.memory x)
    (hiG : ∀ i : ℕ,34600 ≤ i → u.indices i=s.indices i)
    (hrG : ∀ i : ℕ,70 ≤ i → u.registers i=s.registers i) (htG : (tg:ℝ) ≤ gClock) :
    ∃ ticks f,execute (paddedKernel layout) ticks s=some f ∧ Halted (paddedKernel layout) f ∧
      f.pc=layout.size+57 ∧ (ticks:ℝ) ≤ gClock+38*n+63 ∧
      f.indices 0=2*n+1 ∧ B ≤ f.indices 16 ∧ f.indices 16+2*f.indices 0=f.indices 17 ∧
      g.degree<(f.indices 0:WithBot ℕ) ∧
      (∀ i<f.indices 0,readComplex f.memory (f.indices 16) i=g.coeff i) ∧
      (∀ x : ℕ,x<B ∨ f.indices 17 ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,34600 ≤ i → f.indices i=s.indices i) ∧ (∀ i : ℕ,70 ≤ i → f.registers i=s.registers i) := by
  rw [←as_kernel_embed] at heG hsG
  have hnu : u.indices 40500=n := (hiG _ (by decide)).trans hn
  obtain ⟨ts,f,heS,hh,hpc,htS,hCount,hSource,hEnd,hNewDegree,hNewWords,hmS,hiS,hrS⟩:=
    NLADiscriminantPadSuffix.suffix_correct layout n K gs F hKpos g hDegree hSharp hBefore
      u hsG hnu hK hGS hF hWords
  have hBF : B ≤ F := by omega
  refine ⟨tg+ts,f,?_,hh,hpc,?_,hCount,by omega,?_,?_,?_,?_,?_,?_⟩
  · rw [execute_add,heG,Option.bind_some];exact heS
  · have htSR : (ts:ℝ) ≤ 19*(2*(n:ℝ)+1)+44 := by exact_mod_cast htS
    push_cast
    linarith only [htG,htSR]
  · omega
  · simpa only [hCount] using hNewDegree
  · simpa only [hCount,hSource] using hNewWords
  · intro x hx
    have hOld : x<B ∨ F ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl hx
      · right;omega
    have hNew : x<F ∨ F+2*(2*n+1) ≤ x := by
      rcases hx with hx|hx
      · left;omega
      · right;omega
    exact (hmS x hNew).trans (hmG x hOld)
  · intro i hi;exact (hiS i hi).trans (hiG i hi)
  · intro i hi;exact (hrS i (by omega)).trans (hrG i hi)

end NLADiscriminantPadKernel
