module

public import SpectralRegularisation.Implementation.StructuredInverseAfterChildNegativeWork
public import SpectralRegularisation.Implementation.StructuredInverseAfterChildModelWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseAfterChildRepresentation
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot
  NLAStructuredInverseAfterChildProgram NLAStructuredInverseAfterChildSetup NLAStructuredInverseAfterChildModel

theorem raw_read_frame (d : Data) (original actual : ℕ → ℝ) (hLayout : Layout d)
    (hLow : ∀ x, x < d.base → actual x = original x)
    (source rows cols : ℕ) (hSpan : (source,2*rows*cols) ∈ rawSpans d) :
    readRect actual source rows cols = readRect original source rows cols :=
  NLASkinnyDenseSetup.readRect_low_frame original actual source rows cols d.base (hLayout _ hSpan) hLow

theorem nodes_frame (d : Data) (original actual : ℕ → ℝ) (hLayout : Layout d)
    (hLow : ∀ x, x < d.base → actual x = original x) :
    leftValues d actual = leftValues d original ∧ rightValues d actual = rightValues d original := by
  constructor
  · funext i
    exact NLAStoredStructuredProductRoot.nodeWord_low_frame d.n d.leftNodes d.base original actual
      (hLayout (d.leftNodes,2*d.n) (by simp [rawSpans])) hLow i
  · funext i
    exact NLAStoredStructuredProductRoot.nodeWord_low_frame d.n d.rightNodes d.base original actual
      (hLayout (d.rightNodes,2*d.n) (by simp [rawSpans])) hLow i

theorem synthetic_representation (d : Data) (original actual : ℕ → ℝ) (hLayout : Layout d)
    (hLow : ∀ x, x < d.base → actual x = original x)
    (hNeg : readRect actual (negativeBase d) d.n d.n = -readRect original d.k d.n d.n)
    (hAlg : AlgebraInputs d original) :
    NLAStructuredInverseSchurModel.OriginalDisplacement (syntheticData d) actual (readRect original d.schur d.n d.n) ∧
      readRect actual d.t d.n d.n*readRect original d.schur d.n d.n = 1 ∧
      readRect original d.schur d.n d.n*readRect actual d.t d.n d.n = 1 := by
  have hNodes := nodes_frame d original actual hLayout hLow
  have hT := raw_read_frame d original actual hLayout hLow d.t d.n d.n (by simp [rawSpans,squareWords])
  have hP := raw_read_frame d original actual hLayout hLow d.p d.n d.n (by simp [rawSpans,squareWords])
  have hQ := raw_read_frame d original actual hLayout hLow d.q d.n d.n (by simp [rawSpans,squareWords])
  have hLU := raw_read_frame d original actual hLayout hLow d.lu d.n d.w (by simp [rawSpans,thinWords])
  have hUS := raw_read_frame d original actual hLayout hLow d.us d.n d.w (by simp [rawSpans,thinWords])
  have hRV := raw_read_frame d original actual hLayout hLow d.rv d.w d.n
    (by simp [rawSpans,thinWords,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc])
  have hVS := raw_read_frame d original actual hLayout hLow d.vs d.w d.n
    (by simp [rawSpans,thinWords,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc])
  refine ⟨?_,by rw [hT];exact hAlg.child_left_inverse,by rw [hT];exact hAlg.child_right_inverse⟩
  change fromBlocks (diagonal (rightValues d actual)) 0 0 (diagonal (leftValues d actual))*
    fromBlocks (readRect original d.schur d.n d.n) (readRect actual d.q d.n d.n)
      (readRect actual d.p d.n d.n) (readRect actual (negativeBase d) d.n d.n)-
    fromBlocks (readRect original d.schur d.n d.n) (readRect actual d.q d.n d.n)
      (readRect actual d.p d.n d.n) (readRect actual (negativeBase d) d.n d.n)*
      fromBlocks (diagonal (rightValues d actual)) 0 0 (diagonal (leftValues d actual)) =
    fromRows (readRect actual d.us d.n d.w) (readRect actual d.lu d.n d.w)*
      fromCols (readRect actual d.vs d.w d.n) (readRect actual d.rv d.w d.n)
  rw [hNodes.1,hNodes.2,hP,hQ,hNeg,hLU,hUS,hRV,hVS]
  exact synthetic_block_displacement _ _ _ _ _ _ _ _ _ _ hAlg.principal_displacement
    hAlg.upper_displacement hAlg.lower_displacement hAlg.schur_displacement

end NLAStructuredInverseAfterChildRepresentation
