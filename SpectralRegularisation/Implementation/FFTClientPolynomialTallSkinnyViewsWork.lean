module

/- Attributed source port of PolynomialTallSkinnyViewsWork; original pinned source SHA256 3af66f32fb00a34f76e7ea2401a7b841cd61867cd9ca47ae9ea5f73d9e351907. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayViewFrameWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyAlgebraWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyViews
open NLAFFTClientPolynomialTallSkinnyData NLAFFTClientPolynomialTallSkinnyAlgebra
open NLAFFTClientPolynomialCoefficientArrayView NLAFFTClientPolynomialWindowMatrixView NLAFFTClientPolynomialArrayViewFrame

theorem left_view (L : Layout) (outer inner : ℕ) (initial memory : ℕ → ℝ)
    (hCompleted : NLABatchedPolynomialWindowData.Completed (leftLayout L outer inner)
      memory initial (cells L)) (i j : ℕ) (hi : i < L.order) (hj : j < L.order) :
    matrixPolynomial memory (leftPanel L) L.order L.inputCount i j=
      paddedPolynomial initial L.rows L.inner L.inputCount (outer*L.order) (inner*L.order) L.left i j := by
  exact gathered_matrix initial memory L.order L.rows L.inner L.inputCount
    (outer*L.order) (inner*L.order) L.left (leftPanel L) i j hCompleted hi hj

theorem right_view (L : Layout) (inner : ℕ) (initial memory : ℕ → ℝ)
    (hCompleted : NLABatchedPolynomialWindowData.Completed (rightLayout L inner)
      memory initial (cells L)) (i j : ℕ) (hi : i < L.order) (hj : j < L.order) :
    matrixPolynomial memory (rightPanel L) L.order L.inputCount i j=
      paddedPolynomial initial L.inner L.cols L.inputCount (inner*L.order) 0 L.right i j := by
  exact gathered_matrix initial memory L.order L.inner L.cols L.inputCount
    (inner*L.order) 0 L.right (rightPanel L) i j hCompleted hi hj

theorem left_preserved_view (L : Layout) (outer inner : ℕ) (initial left right : ℕ → ℝ)
    (hCompleted : NLABatchedPolynomialWindowData.Completed (leftLayout L outer inner)
      left initial (cells L))
    (hFrame : ∀ z, z < rightPanel L → right z=left z)
    (i j : ℕ) (hi : i < L.order) (hj : j < L.order) :
    matrixPolynomial right (leftPanel L) L.order L.inputCount i j=
      paddedPolynomial initial L.rows L.inner L.inputCount (outer*L.order) (inner*L.order) L.left i j := by
  rw [matrix_prefix left right (leftPanel L) L.order L.inputCount i j (rightPanel L) hFrame
    (by dsimp only [rightPanel,panelWords,panelCount,cells];rfl) hi hj]
  exact left_view L outer inner initial left hCompleted i j hi hj

theorem right_original_view (L : Layout) (inner : ℕ) (initial left right : ℕ → ℝ)
    (hCompleted : NLABatchedPolynomialWindowData.Completed (rightLayout L inner)
      right left (cells L))
    (hPrefix : ∀ z, z < L.arena → left z=initial z)
    (hSpan : L.right+2*((L.inner*L.cols)*L.inputCount) ≤ L.arena)
    (i j : ℕ) (hi : i < L.order) (hj : j < L.order) :
    matrixPolynomial right (rightPanel L) L.order L.inputCount i j=
      paddedPolynomial initial L.inner L.cols L.inputCount (inner*L.order) 0 L.right i j := by
  rw [right_view L inner left right hCompleted i j hi hj]
  exact padded_prefix initial left L.inner L.cols L.inputCount (inner*L.order) 0 L.right i j L.arena hPrefix hSpan

theorem panels_product (L : Layout) (outer inner : ℕ) (initial left right : ℕ → ℝ)
    (hLeft : NLABatchedPolynomialWindowData.Completed (leftLayout L outer inner) left initial (cells L))
    (hRight : NLABatchedPolynomialWindowData.Completed (rightLayout L inner) right left (cells L))
    (hLeftPrefix : ∀ z, z < L.arena → left z=initial z)
    (hRightFrame : ∀ z, z < rightPanel L → right z=left z)
    (hRightSpan : L.right+2*((L.inner*L.cols)*L.inputCount) ≤ L.arena)
    (row col : ℕ) (hr : row < L.order) (hc : col < L.order)
    (hRow : outer*L.order+row < L.rows) (hCol : col < L.cols) :
    NLAFFTClientPolynomialProductTileAlgebra.productPolynomial (productLayout L outer) right row col=
      contribution L initial outer inner row col := by
  unfold NLAFFTClientPolynomialProductTileAlgebra.productPolynomial
  simp only [productLayout]
  unfold NLAFFTClientPolynomialMatrixCoefficientAlgebra.productPolynomial contribution
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro t ht
  rw [left_preserved_view L outer inner initial left right hLeft hRightFrame row t hr t.isLt,
    right_original_view L inner initial left right hRight hLeftPrefix hRightSpan t col t.isLt hc]
  by_cases hk : inner*L.order+t.val < L.inner <;>
    simp [paddedPolynomial,NLAFFTClientPolynomialTallSkinnyAlgebra.term,leftPolynomial,rightPolynomial,hRow,hCol,hk]

end NLAFFTClientPolynomialTallSkinnyViews
