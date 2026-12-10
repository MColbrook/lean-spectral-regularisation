module

/- Attributed source port of BatchedPolynomialProductRowModelWork; original pinned source SHA256 ed6b6a593536823144a2960dc3f5c487e733575a197949fe577174644ba64d1c. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyCorrectnessWork

@[expose] public section

/-! Stored polynomial products are ordinary ofFn prefixes. In particular the
leaf's first product is genuinely truncated before multiplication by U. -/
noncomputable section
namespace NLAFFTClientBatchedPolynomialProductRowModel
open NLAFFTClientPolynomialCoefficientArrayView

def prefixPolynomial (N : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.ofFn N (fun k => p.coeff k.val)

theorem prefix_degree (N : ℕ) (p : Polynomial ℂ) :
    (prefixPolynomial N p).degree<(N:WithBot ℕ) := Polynomial.ofFn_degree_lt _

theorem prefix_coefficient (N : ℕ) (p : Polynomial ℂ) (k : ℕ) :
    (prefixPolynomial N p).coeff k=if k<N then p.coeff k else 0 := by
  by_cases hk : k<N
  · rw [if_pos hk]
    exact Polynomial.ofFn_coeff_eq_val_of_lt _ hk
  · rw [if_neg hk]
    apply Polynomial.coeff_eq_zero_of_degree_lt
    exact (prefix_degree N p).trans_le (by exact_mod_cast Nat.le_of_not_gt hk)

theorem prefix_eq_of_degree_lt (N : ℕ) (p : Polynomial ℂ) (hp : p.degree<(N:WithBot ℕ)) :
    prefixPolynomial N p=p := by
  apply Polynomial.ext
  intro k
  rw [prefix_coefficient]
  by_cases hk : k<N
  · rw [if_pos hk]
  · rw [if_neg hk]
    exact (Polynomial.coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast Nat.le_of_not_gt hk))).symm

theorem stored_product (V : NLAFFTClientPolynomialTallSkinnyData.Layout) (initial memory : ℕ → ℝ)
    (hu : NLAFFTClientPolynomialTallSkinnyCorrectness.Updated V initial memory)
    (row col : ℕ) (hr : row<V.rows) (hc : col<V.cols) :
    rowPolynomial memory V.output V.keep (row*V.cols+col)=
      prefixPolynomial V.keep (NLAFFTClientPolynomialTallSkinnyAlgebra.productPolynomial V initial row col) := by
  unfold rowPolynomial prefixPolynomial
  apply congrArg (Polynomial.ofFn V.keep)
  funext k
  change NLAPolynomialTileAccumulateState.coefficient memory V.output V.cols V.keep row col k.val=_
  exact hu row hr col hc k.val k.isLt

theorem stored_product_exact (V : NLAFFTClientPolynomialTallSkinnyData.Layout) (initial memory : ℕ → ℝ)
    (hu : NLAFFTClientPolynomialTallSkinnyCorrectness.Updated V initial memory)
    (row col : ℕ) (hr : row<V.rows) (hc : col<V.cols)
    (hp : (NLAFFTClientPolynomialTallSkinnyAlgebra.productPolynomial V initial row col).degree<(V.keep:WithBot ℕ)) :
    rowPolynomial memory V.output V.keep (row*V.cols+col)=
      NLAFFTClientPolynomialTallSkinnyAlgebra.productPolynomial V initial row col := by
  rw [stored_product V initial memory hu row col hr hc,prefix_eq_of_degree_lt _ _ hp]

end NLAFFTClientBatchedPolynomialProductRowModel
