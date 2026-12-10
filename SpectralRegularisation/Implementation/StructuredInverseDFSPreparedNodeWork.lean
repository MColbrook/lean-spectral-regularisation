module

public import SpectralRegularisation.Implementation.StructuredInverseDFSNodeModelWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSPreparedNode
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot NLAPositiveGramSchur
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSGatherCall
  NLAStructuredInverseDFSGatherSteps NLAStructuredInverseDFSNodeModel
  NLAStructuredInverseSchurModel
open scoped ComplexOrder

structure Gathered (n w base : ℕ) (original actual : ℕ → ℝ) : Prop where
  principal_eq : readRect actual (principal (n+n) n w base) n n = NLAMatrixMemoryRefinement.readBlock original base (n+n) n 0 0
  upper_eq : readRect actual (upper (n+n) n w base) n n = NLAMatrixMemoryRefinement.readBlock original base (n+n) n 0 1
  lower_eq : readRect actual (lower (n+n) n w base) n n = NLAMatrixMemoryRefinement.readBlock original base (n+n) n 1 0
  lowerRight_eq : readRect actual (lowerRight (n+n) n w base) n n = NLAMatrixMemoryRefinement.readBlock original base (n+n) n 1 1
  leftV_eq : readRect actual (leftV (n+n) n w base) w n = stridedRect original (inputV (n+n) w base) w (n+n) n
  rightV_eq : readRect actual (rightV (n+n) n w base) w n = stridedRect original (inputV (n+n) w base+2*n) w (n+n) n

theorem gathered_of_views (n w base : ℕ) (original actual : ℕ → ℝ)
    (hViews : ∀ step ∈ steps,
      readRect actual (stepDestination (n+n) n w base step) (stepRows n w step) n =
        stridedRect original (stepSource (n+n) n w base step) (stepRows n w step) (n+n) n) :
    Gathered n w base original actual := by
  constructor
  · exact hViews (.inl (0,0)) (by simp [steps])
  · exact hViews (.inl (0,1)) (by simp [steps])
  · exact hViews (.inl (1,0)) (by simp [steps])
  · exact hViews (.inl (1,1)) (by simp [steps])
  · simpa [stepDestination,stepRows,stepSource] using hViews (.inr 0) (by simp [steps])
  · exact hViews (.inr 1) (by simp [steps])

theorem readRect_interval_frame (before after : ℕ → ℝ) (base address rows cols stop : ℕ)
    (hStart : base ≤ address) (hEnd : address+2*rows*cols ≤ stop)
    (hFrame : ∀ x, base ≤ x → x < stop → after x=before x) :
    readRect after address rows cols=readRect before address rows cols := by
  funext i j
  have hRow := Nat.mul_le_mul_left cols (Nat.succ_le_iff.mpr i.isLt)
  have hCol := j.isLt
  apply Complex.ext <;> dsimp [readRect]
  all_goals exact hFrame _ (by omega) (by nlinarith)

theorem contiguous_u_frame (n w base : ℕ) (original actual : ℕ → ℝ)
    (hLow : ∀ x, base ≤ x → x < inputEnd (n+n) w base → actual x=original x) :
    readRect actual (inputU (n+n) w base) n w = readRect original (inputU (n+n) w base) n w ∧
      readRect actual (inputU (n+n) w base+2*n*w) n w = readRect original (inputU (n+n) w base+2*n*w) n w := by
  constructor <;> apply readRect_interval_frame original actual base _ n w (inputEnd (n+n) w base)
  · dsimp only [inputU];omega
  · dsimp only [inputEnd,inputNodes,inputV];nlinarith
  · exact hLow
  · dsimp only [inputU];omega
  · dsimp only [inputEnd,inputNodes,inputV];nlinarith
  · exact hLow

theorem node_halves_frame (n w base : ℕ) (original actual : ℕ → ℝ)
    (hLow : ∀ x, base ≤ x → x < inputEnd (n+n) w base → actual x=original x) :
    leftValues (firstData (n+n) n w base) actual = (fun i : Fin n => nodeValues (n+n) w base original (finSumFinEquiv (.inl i))) ∧
      rightValues (firstData (n+n) n w base) actual = (fun i : Fin n => nodeValues (n+n) w base original (finSumFinEquiv (.inr i))) := by
  constructor
  · funext i
    apply Complex.ext <;> dsimp [leftValues,firstData,nodeValues,NLANodewiseQuotient.complexWord]
    all_goals exact hLow _ (by dsimp only [inputNodes,inputV,inputU];omega) (by
        dsimp only [inputEnd]
        have hi : i.val < n := by simpa only [firstData] using i.isLt
        omega)
  · funext i
    apply Complex.ext <;> dsimp [rightValues,firstData,nodeValues,NLANodewiseQuotient.complexWord]
    all_goals
      have he : inputNodes (n+n) w base+2*n+2*i.val = inputNodes (n+n) w base+2*(n+i.val) := by ring
      simp only [he]
      exact hLow _ (by dsimp only [inputNodes,inputV,inputU];omega) (by
        dsimp only [inputEnd]
        have hi : i.val < n := by simpa only [firstData] using i.isLt
        omega)

/-- The actual gathered arrays satisfy the full block displacement certificate
required after the first child supplies its inverse. -/
theorem gathered_original_displacement (n w base : ℕ) (original actual : ℕ → ℝ)
    (hInput : NodeInput (n+n) w base original) (hG : Gathered n w base original actual)
    (hLow : ∀ x, base ≤ x → x < inputEnd (n+n) w base → actual x=original x) :
    OriginalDisplacement (firstData (n+n) n w base) actual
      (NLAMatrixMemoryRefinement.readBlock original base (n+n) n 0 0) := by
  obtain ⟨hLeft,hRight⟩ := node_halves_frame n w base original actual hLow
  obtain ⟨hU1,hU2⟩ := contiguous_u_frame n w base original actual hLow
  unfold OriginalDisplacement
  rw [hLeft,hRight]
  dsimp only [firstData]
  rw [hG.upper_eq,hG.lower_eq,hG.lowerRight_eq,hG.leftV_eq,hG.rightV_eq,hU1,hU2]
  apply split_displacement n w (nodeValues (n+n) w base original)
    (readRect original base (n+n) (n+n))
    (readRect original (inputU (n+n) w base) (n+n) w)
    (readRect original (inputV (n+n) w base) w (n+n))
  · exact hInput.displacement
  · exact NLAPositiveInverseBlockAlgebra.split_readMatrix original base n
  · exact canonical_u_split n w base original
  · exact canonical_v_split n w base original

theorem gathered_positive (n w base : ℕ) (original actual : ℕ → ℝ)
    (hInput : NodeInput (n+n) w base original) (hG : Gathered n w base original actual) :
    (fromBlocks (NLAMatrixMemoryRefinement.readBlock original base (n+n) n 0 0)
      (readRect actual (upper (n+n) n w base) n n)
      (readRect actual (lower (n+n) n w base) n n)
      (readRect actual (lowerRight (n+n) n w base) n n)).PosDef ∧
      (readRect actual (principal (n+n) n w base) n n).PosDef := by
  constructor
  · rw [hG.upper_eq,hG.lower_eq,hG.lowerRight_eq,
      ←NLAPositiveInverseBlockAlgebra.split_readMatrix original base n]
    exact hInput.positive.submatrix finSumFinEquiv.injective
  · rw [hG.principal_eq]
    exact NLAPositiveInverseBlockAlgebra.first_block_positive original base n hInput.positive

theorem gathered_nodes_injective_apart (n w base : ℕ) (original actual : ℕ → ℝ)
    (hInput : NodeInput (n+n) w base original)
    (hLow : ∀ x, base ≤ x → x < inputEnd (n+n) w base → actual x=original x) :
    Function.Injective (leftValues (firstData (n+n) n w base) actual) ∧
      Function.Injective (rightValues (firstData (n+n) n w base) actual) ∧
      (∀ i j : Fin n, leftValues (firstData (n+n) n w base) actual i ≠
        rightValues (firstData (n+n) n w base) actual j) := by
  obtain ⟨hLeft,hRight⟩ := node_halves_frame n w base original actual hLow
  rw [hLeft,hRight]
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    exact Sum.inl.inj (finSumFinEquiv.injective (hInput.injective hij))
  · intro i j hij
    exact Sum.inr.inj (finSumFinEquiv.injective (hInput.injective hij))
  · intro i j hij
    have he := finSumFinEquiv.injective (hInput.injective hij)
    cases he

end NLAStructuredInverseDFSPreparedNode
