module

public import SpectralRegularisation.Implementation.PolynomialArrayViewFrameWork
public import SpectralRegularisation.Implementation.PolynomialTallSkinnyAlgebraWork

@[expose] public section

noncomputable section
namespace NLAPolynomialTallSkinnyInputReference
open NLAPolynomialTallSkinnyData NLAPolynomialTallSkinnyAlgebra NLAPolynomialArrayViewFrame

def InputsEqual (L : Layout) (initial memory : ℕ → ℝ) : Prop :=
  (∀ row < L.rows, ∀ inner < L.inner,
    leftPolynomial L memory row inner=leftPolynomial L initial row inner) ∧
  (∀ inner < L.inner, ∀ col < L.cols,
    rightPolynomial L memory inner col=rightPolynomial L initial inner col)

theorem inputs_prefix (L : Layout) (initial memory : ℕ → ℝ)
    (hPrefix : ∀ z, z < L.output → memory z=initial z)
    (hLeft : L.left+2*((L.rows*L.inner)*L.inputCount) ≤ L.output)
    (hRight : L.right+2*((L.inner*L.cols)*L.inputCount) ≤ L.output) : InputsEqual L initial memory := by
  constructor
  · intro row hr inner hi
    apply row_prefix initial memory L.left (L.rows*L.inner) L.inputCount (row*L.inner+inner) L.output hPrefix hLeft
    have hm:=Nat.mul_le_mul_right L.inner (show row+1 ≤ L.rows by omega)
    nlinarith only [hm,hi]
  · intro inner hi col hc
    apply row_prefix initial memory L.right (L.inner*L.cols) L.inputCount (inner*L.cols+col) L.output hPrefix hRight
    have hm:=Nat.mul_le_mul_right L.cols (show inner+1 ≤ L.inner by omega)
    nlinarith only [hm,hc]

theorem term_equal (L : Layout) (initial memory : ℕ → ℝ) (hInputs : InputsEqual L initial memory)
    (row col k : ℕ) (hr : row < L.rows) (hc : col < L.cols) :
    NLAPolynomialTallSkinnyAlgebra.term L memory row col k=
      NLAPolynomialTallSkinnyAlgebra.term L initial row col k := by
  by_cases hk : k < L.inner
  · simp only [NLAPolynomialTallSkinnyAlgebra.term,if_pos hk]
    rw [hInputs.1 row hr k hk,hInputs.2 k hk col hc]
  · simp [NLAPolynomialTallSkinnyAlgebra.term,hk]

theorem contribution_equal (L : Layout) (initial memory : ℕ → ℝ) (hInputs : InputsEqual L initial memory)
    (outer inner row col : ℕ) (hr : outer*L.order+row < L.rows) (hc : col < L.cols) :
    contribution L memory outer inner row col=contribution L initial outer inner row col := by
  unfold contribution
  apply Finset.sum_congr rfl
  intro k hk
  exact term_equal L initial memory hInputs (outer*L.order+row) col (inner*L.order+k) hr hc

theorem partial_equal (L : Layout) (initial memory : ℕ → ℝ) (hInputs : InputsEqual L initial memory)
    (outer blocks row col : ℕ) (hr : outer*L.order+row < L.rows) (hc : col < L.cols) :
    partialProduct L memory outer blocks row col=partialProduct L initial outer blocks row col := by
  unfold partialProduct
  apply Finset.sum_congr rfl
  intro inner hi
  exact contribution_equal L initial memory hInputs outer inner row col hr hc

theorem product_equal (L : Layout) (initial memory : ℕ → ℝ) (hInputs : InputsEqual L initial memory)
    (row col : ℕ) (hr : row < L.rows) (hc : col < L.cols) :
    productPolynomial L memory row col=productPolynomial L initial row col := by
  unfold productPolynomial
  apply Finset.sum_congr rfl
  intro inner hi
  have hk:=Finset.mem_range.mp hi
  rw [hInputs.1 row hr inner hk,hInputs.2 inner hk col hc]

end NLAPolynomialTallSkinnyInputReference
