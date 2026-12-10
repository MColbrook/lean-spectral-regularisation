module

public import SpectralRegularisation.Implementation.StructuredNodeExtensionValuesWork
public import SpectralRegularisation.Implementation.StructuredInverseGeneratorPaddingWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseRawInput
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot
  NLAStructuredNodeExtensionValues NLAStructuredInversePaddingAlgebra
  NLAStructuredInversePaddingDisplacement NLAStructuredInverseDFSNodeModel
  NLAStructuredInverseDFSLayout NLAIdentityPaddingRefinement
open scoped ComplexOrder

/-- Mathematical promises about the original ordinary coefficient, generator
and node arrays. No padded data, inverse, pivot or execution witness is input. -/
structure RawInput (n w a u v nodes : ℕ) (memory : ℕ → ℝ) : Prop where
  positive : (readRect memory a n n).PosDef
  displacement : diagonal (nodeList memory nodes n)*readRect memory a n n-
    readRect memory a n n*diagonal (nodeList memory nodes n)=
      readRect memory u n w*readRect memory v w n
  injective : Function.Injective (nodeList memory nodes n)
  node_bound : ∀ i, ‖nodeList memory nodes n i‖ ≤ 16

theorem readRect_square (memory : ℕ → ℝ) (base n : ℕ) :
    readRect memory base n n=NLAMatrixMemoryRefinement.readMatrix memory base n := rfl

theorem readRect_words (before after : ℕ → ℝ) (base rows cols : ℕ)
    (h : ∀ j<2*rows*cols, after (base+j)=before (base+j)) :
    readRect after base rows cols=readRect before base rows cols := by
  funext i j
  have hr := Nat.mul_le_mul_left cols (Nat.succ_le_of_lt i.isLt)
  have hc := j.isLt
  apply Complex.ext <;> dsimp [readRect]
  · exact h _ (by nlinarith)
  · simpa only [Nat.add_assoc] using h (2*(cols*i.val+j.val)+1) (by nlinarith)

theorem readRect_prefix (before after : ℕ → ℝ) (base rows cols limit : ℕ)
    (hEnd : base+2*rows*cols ≤ limit) (h : ∀ x<limit, after x=before x) :
    readRect after base rows cols=readRect before base rows cols := by
  apply readRect_words
  intro j hj
  exact h _ (by omega)

theorem nodeList_prefix (before after : ℕ → ℝ) (base count limit : ℕ)
    (hEnd : base+2*count ≤ limit) (h : ∀ x<limit, after x=before x) :
    nodeList after base count=nodeList before base count := by
  funext i
  have hi := i.isLt
  apply Complex.ext <;> dsimp [nodeList] <;> apply h <;> omega

/-- Actual postconditions of the four preprocessing routines imply exactly
the canonical dyadic DFS certificate, with the same displacement width. -/
theorem padded_node_input (n N w a u v nodes base : ℕ) (hN : n ≤ N)
    (before after : ℕ → ℝ) (hRaw : RawInput n w a u v nodes before)
    (hA : readRect after base N N=paddedIdentity n N hN (readRect before a n n))
    (hU : readRect after (inputU N w base) N w=paddedU n N w hN (readRect before u n w))
    (hV : readRect after (inputV N w base) w N=paddedV n N w hN (readRect before v w n))
    (hNodes : nodeList after (inputNodes N w base) N=extendedNodes n N hN (nodeList before nodes n)) :
    NodeInput N w base after := by
  have hCanonicalNodes : nodeValues N w base after=nodeList after (inputNodes N w base) N := rfl
  constructor
  · rw [hA]
    exact paddedIdentity_posDef n N hN _ hRaw.positive
  · rw [hCanonicalNodes,hNodes,hA,hU,hV]
    exact padded_displacement n N w hN _ _ _ _ hRaw.displacement
  · rw [hCanonicalNodes,hNodes]
    exact extendedNodes_injective n N hN _ hRaw.injective hRaw.node_bound

end NLAStructuredInverseRawInput
