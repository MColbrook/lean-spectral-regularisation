module

/- Attributed higher-client port of ReferenceCauchyPencilScalarEntryBoundsWork; original
guarded source SHA256 4be54b60c9fd70e36f1cdfa514d67e086e804ae55f05fd85e2a5593596b45a2f.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilScalarEntryRoundTripWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilScalarEntry
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAReferenceCauchyPencilLayout

theorem complex_low_frame (initial memory : ℕ→ℝ) (base index cutoff : ℕ)
    (h : ∀ x,x<cutoff → memory x=initial x) (hEnd : base+2*(index+1)≤cutoff) :
    readComplex memory base index=readComplex initial base index := by
  apply Complex.ext <;> simp only [readComplex]
  · exact h _ (by omega)
  · exact h _ (by omega)

theorem complex_high_frame (initial memory : ℕ→ℝ) (base index cutoff : ℕ)
    (h : ∀ x,cutoff≤x → memory x=initial x) (hBase : cutoff≤base) :
    readComplex memory base index=readComplex initial base index := by
  apply Complex.ext <;> simp only [readComplex]
  · exact h _ (by omega)
  · exact h _ (by omega)

theorem multipoint_output_lower (radix n B : ℕ) : B≤NLAFFTClientMultipointAllocationResult.outputBase radix n B := by
  unfold NLAFFTClientMultipointAllocationResult.outputBase NLAFFTClientPolynomialMultipointLayout.remainderBase
    NLAFFTClientPolynomialMultipointLayout.treeEnd NLAPolynomialProductTreeLayout.levelBase
  omega

theorem multipoint_arena_lower (radix N n B : ℕ) : B≤NLAFFTClientMultipointAllocationResult.arenaEnd radix N n B := by
  unfold NLAFFTClientMultipointAllocationResult.arenaEnd NLAFFTClientMultipointAllocationResult.compactFront
    NLAFFTClientPolynomialMultipointLayout.workspaceEnd NLAFFTClientPolynomialMultipointLayout.workspace
    NLAFFTClientPolynomialMultipointLayout.remainderBase NLAFFTClientPolynomialMultipointLayout.treeEnd
    NLAPolynomialProductTreeLayout.levelBase
  omega

theorem scalar_node_lower (radix n B : ℕ) : B≤NLAFFTClientScalarCauchyEvaluationData.nodeBase radix n B := by
  unfold NLAFFTClientScalarCauchyEvaluationData.nodeBase NLAFFTClientScalarCauchyNumeratorSetup.endAddress
    NLAFFTClientPolynomialWeightedTreeInvariant.weightedBase NLAFFTClientScalarCauchyNumeratorSetup.treeBase
    NLAPolynomialProductTreeLayout.levelBase
  omega

theorem denominator_above_dead_buffer (radix n B : ℕ) :
    B+2*(n+1)≤NLAFFTClientScalarCauchyEvaluationMetadata.denominatorValuesBase radix n B := by
  have ha:=scalar_node_lower radix n B
  have hb:=multipoint_arena_lower radix (NLAFFTClientScalarCauchyEvaluationData.capacity n)
    (n+1) (NLAFFTClientScalarCauchyEvaluationData.firstArena radix n B)
  have hc:=multipoint_output_lower radix (n+1) (NLAFFTClientScalarCauchyEvaluationData.firstEnd radix n B)
  change _≤NLAFFTClientMultipointAllocationResult.outputBase radix (n+1) (NLAFFTClientScalarCauchyEvaluationData.firstEnd radix n B)
  change NLAFFTClientScalarCauchyEvaluationData.firstArena radix n B≤NLAFFTClientScalarCauchyEvaluationData.firstEnd radix n B at hb
  unfold NLAFFTClientScalarCauchyEvaluationData.firstArena NLAFFTClientScalarCauchyEvaluationData.samples at hb
  omega

theorem cauchySum_congr (n : ℕ) (p a b q c d : ℕ→ℂ) (z : ℂ)
    (hp : ∀ i,i<n → p i=q i) (ha : ∀ i,i<n → a i=c i) (hb : ∀ i,i<n → b i=d i) :
    NLAScalarCauchyNumeratorAlgebra.cauchySum n p a b z=
      NLAScalarCauchyNumeratorAlgebra.cauchySum n q c d z := by
  unfold NLAScalarCauchyNumeratorAlgebra.cauchySum
  apply Finset.sum_congr rfl
  intro i hi
  rw [hp i (Finset.mem_range.mp hi),ha i (Finset.mem_range.mp hi),hb i (Finset.mem_range.mp hi)]

theorem pointProduct_congr (n : ℕ) (p q : ℕ→ℂ) (h : ∀ i,i<n → p i=q i) :
    NLAPolynomialInterpolationAlgebra.pointProduct n p=NLAPolynomialInterpolationAlgebra.pointProduct n q := by
  rw [NLAPolynomialInterpolationAlgebra.pointProduct_eq,NLAPolynomialInterpolationAlgebra.pointProduct_eq]
  apply Finset.prod_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem right_index_end (n k column i right B : ℕ) (hi : i<n) (hc : column<k)
    (hBefore : right+2*n*k≤B) : right+2*(i*k+column+1)≤B := by
  have hh:=Nat.mul_le_mul_right k (show i+1≤n by omega)
  nlinarith only [hh,hc,hBefore]

end NLAFFTClientReferenceCauchyPencilScalarEntry
