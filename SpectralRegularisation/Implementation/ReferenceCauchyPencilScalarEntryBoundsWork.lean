module

public import SpectralRegularisation.Implementation.ReferenceCauchyPencilScalarEntryRoundTripWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilScalarEntry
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

theorem multipoint_output_lower (radix n B : ℕ) : B≤NLAMultipointAllocationResult.outputBase radix n B := by
  unfold NLAMultipointAllocationResult.outputBase NLAPolynomialMultipointLayout.remainderBase
    NLAPolynomialMultipointLayout.treeEnd NLAPolynomialProductTreeLayout.levelBase
  omega

theorem multipoint_arena_lower (radix N n B : ℕ) : B≤NLAMultipointAllocationResult.arenaEnd radix N n B := by
  unfold NLAMultipointAllocationResult.arenaEnd NLAMultipointAllocationResult.compactFront
    NLAPolynomialMultipointLayout.workspaceEnd NLAPolynomialMultipointLayout.workspace
    NLAPolynomialMultipointLayout.remainderBase NLAPolynomialMultipointLayout.treeEnd
    NLAPolynomialProductTreeLayout.levelBase
  omega

theorem scalar_node_lower (radix n B : ℕ) : B≤NLAScalarCauchyEvaluationData.nodeBase radix n B := by
  unfold NLAScalarCauchyEvaluationData.nodeBase NLAScalarCauchyNumeratorSetup.endAddress
    NLAPolynomialWeightedTreeInvariant.weightedBase NLAScalarCauchyNumeratorSetup.treeBase
    NLAPolynomialProductTreeLayout.levelBase
  omega

theorem denominator_above_dead_buffer (radix n B : ℕ) :
    B+2*(n+1)≤NLAScalarCauchyEvaluationMetadata.denominatorValuesBase radix n B := by
  have ha:=scalar_node_lower radix n B
  have hb:=multipoint_arena_lower radix (NLAScalarCauchyEvaluationData.capacity n)
    (n+1) (NLAScalarCauchyEvaluationData.firstArena radix n B)
  have hc:=multipoint_output_lower radix (n+1) (NLAScalarCauchyEvaluationData.firstEnd radix n B)
  change _≤NLAMultipointAllocationResult.outputBase radix (n+1) (NLAScalarCauchyEvaluationData.firstEnd radix n B)
  change NLAScalarCauchyEvaluationData.firstArena radix n B≤NLAScalarCauchyEvaluationData.firstEnd radix n B at hb
  unfold NLAScalarCauchyEvaluationData.firstArena NLAScalarCauchyEvaluationData.samples at hb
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

end NLAReferenceCauchyPencilScalarEntry
