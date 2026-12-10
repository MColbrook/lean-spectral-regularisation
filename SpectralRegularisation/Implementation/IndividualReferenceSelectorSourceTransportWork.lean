module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorGapMathWork

@[expose] public section

/-! Source-word transport only on valid stored ranges. This never infers
equality of an unbounded heap or of out-of-range node functions. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorSourceTransport
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorGapMath

theorem readComplex_prefix (old new : ℕ → ℝ) (F base i : ℕ)
    (hm : ∀ a,a<F → new a=old a) (hSpan : base+2*i+2 ≤ F) :
    readComplex new base i=readComplex old base i := by
  simp only [readComplex]
  rw [hm _ (by omega),hm _ (by omega)]

theorem scan_congr (f g : ℕ → ℝ) (i n : ℕ)
    (hSeed : f (firstOther i)=g (firstOther i)) (hValues : ∀ j,j<n → f j=g j) :
    scan f i n=scan g i n := by
  induction n with
  | zero => exact hSeed
  | succ n ih =>
    have hOld:=ih (fun j hj=>hValues j (by omega))
    simp only [scan,hOld,hValues n (by omega)]

theorem gapSq_transport (old new : ℕ → ℝ) (n nodes i : ℕ) (hn : 2 ≤ n) (hi : i<n)
    (hWords : ∀ j,j<n → readComplex new nodes j=readComplex old nodes j) :
    gapSq n new nodes i=gapSq n old nodes i := by
  rw [gapSq_eq_scan,gapSq_eq_scan]
  apply scan_congr
  · have hOther:=firstOther_valid n i hn hi
    simp only [distanceSq,hWords i hi,hWords (firstOther i) hOther.1]
  · intro j hj
    simp only [distanceSq,hWords i hi,hWords j hj]

end NLAIndividualReferenceSelectorSourceTransport
end
