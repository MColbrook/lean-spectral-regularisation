module

/- Attributed source port of PolynomialTallSkinnyAlgebraWork; original pinned source SHA256 56c6348b84e0a251b9299f201f652dc53545a990e628f7835e03ce7ac4ba3fc3. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyAlgebra
open NLAFFTClientPolynomialTallSkinnyData NLAFFTClientPolynomialCoefficientArrayView

def leftPolynomial (L : Layout) (memory : ℕ → ℝ) (row inner : ℕ) : Polynomial ℂ :=
  rowPolynomial memory L.left L.inputCount (row*L.inner+inner)

def rightPolynomial (L : Layout) (memory : ℕ → ℝ) (inner col : ℕ) : Polynomial ℂ :=
  rowPolynomial memory L.right L.inputCount (inner*L.cols+col)

def term (L : Layout) (memory : ℕ → ℝ) (row col inner : ℕ) : Polynomial ℂ :=
  if inner < L.inner then leftPolynomial L memory row inner*rightPolynomial L memory inner col else 0

def contribution (L : Layout) (memory : ℕ → ℝ) (outer inner row col : ℕ) : Polynomial ℂ :=
  ∑ k∈Finset.range L.order,term L memory (outer*L.order+row) col (inner*L.order+k)

def partialProduct (L : Layout) (memory : ℕ → ℝ) (outer blocks row col : ℕ) : Polynomial ℂ :=
  ∑ inner∈Finset.range blocks,contribution L memory outer inner row col

def productPolynomial (L : Layout) (memory : ℕ → ℝ) (row col : ℕ) : Polynomial ℂ :=
  ∑ inner∈Finset.range L.inner,leftPolynomial L memory row inner*rightPolynomial L memory inner col

/-- The elementary sum partition is the generic additive version of the
previously checked DenseSkinnyBlockSum argument; no algorithm/cost is inferred. -/
theorem sum_range_blocks {A : Type*} [AddCommMonoid A] (width blocks : ℕ) (f : ℕ → A) :
    (∑ k∈Finset.range (blocks*width),f k)=
      ∑ block∈Finset.range blocks,∑ k∈Finset.range width,f (block*width+k) := by
  induction blocks with
  | zero => simp
  | succ blocks ih => rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]

theorem partial_zero (L : Layout) (memory : ℕ → ℝ) (outer row col : ℕ) :
    partialProduct L memory outer 0 row col=0 := by simp [partialProduct]

theorem partial_succ (L : Layout) (memory : ℕ → ℝ) (outer blocks row col : ℕ) :
    partialProduct L memory outer (blocks+1) row col=
      partialProduct L memory outer blocks row col+contribution L memory outer blocks row col := by
  simp [partialProduct,Finset.sum_range_succ]

theorem partial_entry (L : Layout) (memory : ℕ → ℝ) (outer blocks row col : ℕ) :
    partialProduct L memory outer blocks row col=
      ∑ k∈Finset.range (blocks*L.order),term L memory (outer*L.order+row) col k := by
  exact (sum_range_blocks L.order blocks (term L memory (outer*L.order+row) col)).symm

theorem padded_sum (L : Layout) (memory : ℕ → ℝ) (row col limit : ℕ) (hCover : L.inner ≤ limit) :
    (∑ k∈Finset.range limit,term L memory row col k)=productPolynomial L memory row col := by
  have hSubset : (∑ k∈Finset.range L.inner,term L memory row col k)=
      ∑ k∈Finset.range limit,term L memory row col k := by
    apply Finset.sum_subset (Finset.range_mono hCover)
    intro k hk hn
    simp only [Finset.mem_range] at hn
    simp [term,hn]
  rw [←hSubset]
  unfold productPolynomial
  apply Finset.sum_congr rfl
  intro k hk
  simp [term,Finset.mem_range.mp hk]

theorem partial_complete (L : Layout) (memory : ℕ → ℝ) (outer blocks row col : ℕ)
    (hCover : L.inner ≤ blocks*L.order) :
    partialProduct L memory outer blocks row col=productPolynomial L memory (outer*L.order+row) col := by
  rw [partial_entry]
  exact padded_sum L memory (outer*L.order+row) col (blocks*L.order) hCover

end NLAFFTClientPolynomialTallSkinnyAlgebra
