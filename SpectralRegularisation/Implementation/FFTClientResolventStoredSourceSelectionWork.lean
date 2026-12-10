module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventStoredSourceSelectionWork; original source SHA256
773c5305e303bd77d9aae1362635d9c47d09c556d51ffc8365246dc2f3dea0e4. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventStoredSourceSmallWork
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorRootWork
public import SpectralRegularisation.Implementation.ResolventSourceRankPositiveWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventStoredSourceSelection
open Matrix DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAResolventTrueVectors NLAFFTClientResolventStoredSourceData NLAFFTClientResolventStoredSourceSmall
open NLAFFTClientResolventQueryCofactorMeaning NLASelectedCofactorBatchMeaning NLAFFTClientResolventQueryCofactorGeometry

theorem right_selected {n r s : ℕ} (D : SourceData n r s)
    (radix count queries lambda Q F SH B ticks node : ℕ) (initial final : MachineState)
    (hWords : SourceWords D lambda Q F SH initial.memory)
    (hResult : NLAFFTClientResolventQueryCofactorRoot.Output true radix n r s count queries lambda F SH Q B ticks initial final)
    (hn : node<count) :
    ∃a b : Fin r,
      maximal (NLAResolventVectorAlgebra.rightSmall D.eigenvals (readComplex initial.memory queries node) D.Q D.F D.S).adjugate a b ∧
      (∀i j : Fin r,
        ‖(NLAResolventVectorAlgebra.rightSmall D.eigenvals (readComplex initial.memory queries node) D.Q D.F D.S).adjugate i j‖=
          ‖(NLAResolventVectorAlgebra.rightSmall D.eigenvals (readComplex initial.memory queries node) D.Q D.F D.S).adjugate a b‖ →
            a.val*r+b.val ≤ i.val*r+j.val) ∧
      (∀i : Fin r,readComplex final.memory (vectorBase true radix n r count B) (i.val*count+node)=
        (NLAResolventVectorAlgebra.rightSmall D.eigenvals (readComplex initial.memory queries node) D.Q D.F D.S).adjugate i b) := by
  have hSelected:=hResult.selected node hn
  obtain ⟨a,b,hm,hfirst,hvalues⟩:=hSelected (NLAResolventSourceRankPositive.ranks_positive D).1
  have hMatrix:=rightSmall_eq D lambda Q F SH queries node initial.memory hWords
  rw [hMatrix] at hm hfirst hvalues
  refine ⟨a,b,hm,hfirst,?_⟩
  intro i
  simpa only [selectedIndex,selectedValue,↓reduceIte] using hvalues i

theorem left_selected {n r s : ℕ} (D : SourceData n r s)
    (radix count queries lambda Q F SH B ticks node : ℕ) (initial final : MachineState)
    (hWords : SourceWords D lambda Q F SH initial.memory)
    (hResult : NLAFFTClientResolventQueryCofactorRoot.Output false radix n s r count queries lambda Q F SH B ticks initial final)
    (hn : node<count) :
    ∃a b : Fin s,
      maximal (NLAResolventVectorAlgebra.leftSmall D.eigenvals (readComplex initial.memory queries node) D.Q D.F D.S).adjugate a b ∧
      (∀i j : Fin s,
        ‖(NLAResolventVectorAlgebra.leftSmall D.eigenvals (readComplex initial.memory queries node) D.Q D.F D.S).adjugate i j‖=
          ‖(NLAResolventVectorAlgebra.leftSmall D.eigenvals (readComplex initial.memory queries node) D.Q D.F D.S).adjugate a b‖ →
            a.val*s+b.val ≤ i.val*s+j.val) ∧
      (∀i : Fin s,readComplex final.memory (vectorBase false radix n s count B) (node*s+i.val)=
        (NLAResolventVectorAlgebra.leftSmall D.eigenvals (readComplex initial.memory queries node) D.Q D.F D.S).adjugate a i) := by
  have hSelected:=hResult.selected node hn
  obtain ⟨a,b,hm,hfirst,hvalues⟩:=hSelected (NLAResolventSourceRankPositive.ranks_positive D).2
  have hMatrix:=leftSmall_eq D lambda Q F SH queries node initial.memory hWords
  rw [hMatrix] at hm hfirst hvalues
  refine ⟨a,b,hm,hfirst,?_⟩
  intro i
  simpa only [selectedIndex,selectedValue,Bool.false_eq_true,↓reduceIte] using hvalues i

end NLAFFTClientResolventStoredSourceSelection
