module

public import SpectralRegularisation.Implementation.StructuredInverseDFSAssemblyFramesWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSParentCertificate
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSNodeModel
  NLAStructuredInverseDFSPreparedNode NLAStructuredInverseSchurModel
  NLAStructuredInverseDFSRawFrames NLAStructuredInverseDFSRawFrameClients
  NLAStructuredInverseDFSAssemblyFrames
open scoped ComplexOrder

/-- Parent facts derived from the actual input and copied block arrays.
M and A name the unchanged mathematical original blocks, not supplied inverses. -/
structure ParentCertificate (n w base : ℕ) (M : CMatrix n) (A : CMatrix (n+n))
    (memory : ℕ → ℝ) : Prop where
  displacement : OriginalDisplacement (firstData (n+n) n w base) memory M
  positive : (fromBlocks M (readRect memory (upper (n+n) n w base) n n)
    (readRect memory (lower (n+n) n w base) n n)
    (readRect memory (lowerRight (n+n) n w base) n n)).PosDef
  left_injective : Function.Injective (leftValues (firstData (n+n) n w base) memory)
  right_injective : Function.Injective (rightValues (firstData (n+n) n w base) memory)
  apart : ∀ i j : Fin n, leftValues (firstData (n+n) n w base) memory i ≠
    rightValues (firstData (n+n) n w base) memory j
  split : NLAPositiveGramSchur.splitMatrix n n A=fromBlocks M
    (readRect memory (upper (n+n) n w base) n n)
    (readRect memory (lower (n+n) n w base) n n)
    (readRect memory (lowerRight (n+n) n w base) n n)

theorem parent_certificate_of_gathered (n w base : ℕ) (original actual : ℕ → ℝ)
    (hInput : NodeInput (n+n) w base original) (hG : Gathered n w base original actual)
    (hLow : ∀ x, base ≤ x → x < inputEnd (n+n) w base → actual x=original x) :
    ParentCertificate n w base (NLAMatrixMemoryRefinement.readBlock original base (n+n) n 0 0)
      (readRect original base (n+n) (n+n)) actual := by
  obtain ⟨hL,hR,hA⟩ := gathered_nodes_injective_apart n w base original actual hInput hLow
  refine ⟨gathered_original_displacement n w base original actual hInput hG hLow,
    (gathered_positive n w base original actual hInput hG).1,hL,hR,hA,?_⟩
  rw [hG.upper_eq,hG.lower_eq,hG.lowerRight_eq]
  exact NLAPositiveInverseBlockAlgebra.split_readMatrix original base n

theorem ParentCertificate.transfer (n w base : ℕ) (M : CMatrix n) (A : CMatrix (n+n))
    (before after : ℕ → ℝ) (h : ParentCertificate n w base M A before)
    (hFrame : RawFrame (firstData (n+n) n w base) before after) :
    ParentCertificate n w base M A after := by
  obtain ⟨hL,hR⟩ := RawFrame.nodes _ before after hFrame
  obtain ⟨hB,hC,hD⟩ := RawFrame.blocks _ before after hFrame
  dsimp only [firstData] at hB hC hD
  refine ⟨transfer_displacement (firstData (n+n) n w base) before after M h.displacement hFrame,
    RawFrame.positive_block (firstData (n+n) n w base) before after M hFrame h.positive,?_,?_,?_,?_⟩
  · rw [hL];exact h.left_injective
  · rw [hR];exact h.right_injective
  · rw [hL,hR];exact h.apart
  · rw [hB,hC,hD];exact h.split

end NLAStructuredInverseDFSParentCertificate

