module

/- Attributed source port of PolynomialTallSkinnyContentWork; original pinned source SHA256 bacb9065e27464b6c459d8c991fcd50f2bd8aa07730ad0a8cab0486907630f7b. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyBodySemanticWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyInputReferenceWork
public import SpectralRegularisation.Implementation.PolynomialTileRowGeometryWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyContent
open NLAFFTClientPolynomialTallSkinnyData NLAFFTClientPolynomialTallSkinnyAlgebra

def expectedPolynomial (L : Layout) (initial : ℕ → ℝ) (outer inner row col : ℕ) : Polynomial ℂ :=
  if row < outer*L.order then productPolynomial L initial row col
  else if row < (outer+1)*L.order then partialProduct L initial outer inner (row-outer*L.order) col
  else 0

def Content (L : Layout) (initial memory : ℕ → ℝ) (outer inner : ℕ) : Prop :=
  ∀ row < L.rows, ∀ col < L.cols, ∀ k < L.keep,
    NLAPolynomialTileAccumulateState.coefficient memory L.output L.cols L.keep row col k=
      (expectedPolynomial L initial outer inner row col).coeff k

def OuterContent (L : Layout) (initial memory : ℕ → ℝ) (outer : ℕ) : Prop :=
  ∀ row < L.rows, ∀ col < L.cols, ∀ k < L.keep,
    NLAPolynomialTileAccumulateState.coefficient memory L.output L.cols L.keep row col k=
      (if row < outer*L.order then productPolynomial L initial row col else 0).coeff k

theorem expected_inner_zero (L : Layout) (initial : ℕ → ℝ) (outer row col : ℕ) :
    expectedPolynomial L initial outer 0 row col=
      if row < outer*L.order then productPolynomial L initial row col else 0 := by
  simp [expectedPolynomial,partial_zero]

theorem expected_active (L : Layout) (initial : ℕ → ℝ) (outer inner row col : ℕ)
    (hLower : outer*L.order ≤ row) (hUpper : row < (outer+1)*L.order) :
    expectedPolynomial L initial outer inner row col=
      partialProduct L initial outer inner (row-outer*L.order) col := by
  simp only [expectedPolynomial,if_neg (show ¬row < outer*L.order by omega),if_pos hUpper]

theorem expected_succ_active (L : Layout) (initial : ℕ → ℝ) (outer inner row col : ℕ)
    (hLower : outer*L.order ≤ row) (hUpper : row < (outer+1)*L.order) :
    expectedPolynomial L initial outer (inner+1) row col=
      expectedPolynomial L initial outer inner row col+
        contribution L initial outer inner (row-outer*L.order) col := by
  rw [expected_active L initial outer (inner+1) row col hLower hUpper,
    expected_active L initial outer inner row col hLower hUpper,partial_succ]

theorem expected_succ_outside (L : Layout) (initial : ℕ → ℝ) (outer inner row col : ℕ)
    (hOutside : row < outer*L.order ∨ (outer+1)*L.order ≤ row) :
    expectedPolynomial L initial outer (inner+1) row col=expectedPolynomial L initial outer inner row col := by
  rcases hOutside with hOutside|hOutside
  · simp only [expectedPolynomial,if_pos hOutside]
  · have hOrder:=Nat.mul_le_mul_right L.order (show outer ≤ outer+1 by omega)
    simp only [expectedPolynomial,if_neg (show ¬row < outer*L.order by omega),
      if_neg (show ¬row < (outer+1)*L.order by omega)]

theorem active_row_bounds (L : Layout) (outer row : ℕ) (hr : row < L.rows)
    (hLower : outer*L.order ≤ row) (hUpper : row < (outer+1)*L.order) :
    outer*L.order+(row-outer*L.order)=row ∧
      row-outer*L.order < NLAPolynomialTileAccumulateData.copiedRows
        (NLAFFTClientPolynomialProductTileData.accumulateLayout (productLayout L outer)) := by
  have hUpper' : row < outer*L.order+L.order := by simpa [Nat.add_mul] using hUpper
  refine ⟨by omega,?_⟩
  change row-outer*L.order < min L.order (L.rows-outer*L.order)
  exact lt_min (by omega) (by omega)

theorem expected_complete (L : Layout) (initial : ℕ → ℝ) (outer blocks row col : ℕ)
    (hCover : L.inner ≤ blocks*L.order) :
    expectedPolynomial L initial outer blocks row col=
      if row < (outer+1)*L.order then productPolynomial L initial row col else 0 := by
  by_cases hEarly : row < outer*L.order
  · have hOrder:=Nat.mul_le_mul_right L.order (show outer ≤ outer+1 by omega)
    have hUpper : row < (outer+1)*L.order := by omega
    simp only [expectedPolynomial,if_pos hEarly,if_pos hUpper]
  · by_cases hUpper : row < (outer+1)*L.order
    · simp only [expectedPolynomial,if_neg hEarly,if_pos hUpper]
      rw [partial_complete L initial outer blocks (row-outer*L.order) col hCover,
        show outer*L.order+(row-outer*L.order)=row by omega]
    · simp only [expectedPolynomial,if_neg hEarly,if_neg hUpper]

theorem outer_to_inner (L : Layout) (initial memory : ℕ → ℝ) (outer : ℕ)
    (h : OuterContent L initial memory outer) : Content L initial memory outer 0 := by
  intro row hr col hc k hk
  rw [expected_inner_zero]
  exact h row hr col hc k hk

theorem inner_to_outer (L : Layout) (initial memory : ℕ → ℝ) (outer blocks : ℕ)
    (h : Content L initial memory outer blocks) (hCover : L.inner ≤ blocks*L.order) :
    OuterContent L initial memory (outer+1) := by
  intro row hr col hc k hk
  have hRow:=h row hr col hc k hk
  rw [expected_complete L initial outer blocks row col hCover] at hRow
  exact hRow

theorem outer_complete (L : Layout) (initial memory : ℕ → ℝ) (blocks : ℕ)
    (h : OuterContent L initial memory blocks) (hCover : L.rows ≤ blocks*L.order) :
    ∀ row < L.rows, ∀ col < L.cols, ∀ k < L.keep,
      NLAPolynomialTileAccumulateState.coefficient memory L.output L.cols L.keep row col k=
        (productPolynomial L initial row col).coeff k := by
  intro row hr col hc k hk
  have hRow:=h row hr col hc k hk
  simpa only [if_pos (show row < blocks*L.order by omega)] using hRow

theorem outer_zero (L : Layout) (initial memory : ℕ → ℝ)
    (hZero : ∀ z < outputWords L, memory (L.output+z)=0) : OuterContent L initial memory 0 := by
  intro row hr col hc k hk
  have hm:=Nat.mul_le_mul_right L.cols (show row+1 ≤ L.rows by omega)
  have hCell : row*L.cols+col < L.rows*L.cols := by nlinarith only [hm,hc]
  have hm2:=Nat.mul_le_mul_right L.keep (show row*L.cols+col+1 ≤ L.rows*L.cols by omega)
  have hIndex : (row*L.cols+col)*L.keep+k < outputCount L := by
    dsimp only [outputCount,outputStride]
    nlinarith only [hm2,hk]
  simp only [Nat.zero_mul,if_neg (Nat.not_lt_zero row),Polynomial.coeff_zero]
  apply Complex.ext
  · exact hZero _ (by dsimp only [outputWords];omega)
  · have hAddr : L.output+2*((row*L.cols+col)*L.keep+k)+1=
        L.output+(2*((row*L.cols+col)*L.keep+k)+1) := by omega
    change memory (L.output+2*((row*L.cols+col)*L.keep+k)+1)=0
    rw [hAddr]
    exact hZero _ (by dsimp only [outputWords];omega)

end NLAFFTClientPolynomialTallSkinnyContent
