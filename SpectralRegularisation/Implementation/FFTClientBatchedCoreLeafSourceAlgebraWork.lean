module

/- Attributed source port of BatchedCoreLeafSourceAlgebraWork; original pinned source SHA256 9fd06f12e2e260af99b01e6c4a4391b67173b229e47f575b7692df0bc8d6f4e5. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafAlgebraWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLowerSourceIdentityWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafSourceAlgebra
open Polynomial NLABatchedPolynomialSplit NLAFFTClientBatchedPolynomialProductRowModel
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreFirstProductModel
open NLAFFTClientBatchedCoreLeafAlgebra NLAFFTClientBatchedCoreOriginalLowWindow
open NLAFFTClientBatchedCoreLowerSourceIdentity NLAFFTClientBatchedCoreWeightChunkModel
open NLAFFTClientPolynomialCoefficientArrayView

theorem prefix_eq_low (N : ℕ) (p : Polynomial ℂ) : prefixPolynomial N p=low N p := by
  apply Polynomial.ext
  intro k
  rw [prefix_coefficient]
  by_cases hk : k<N
  · rw [if_pos hk]
    exact (NLANewtonReciprocal.truncate_coeff_below N p k hk).symm
  · rw [if_neg hk]
    exact (Polynomial.coeff_eq_zero_of_degree_lt ((low_degree_lt N p).trans_le
      (by exact_mod_cast Nat.le_of_not_gt hk))).symm

theorem low_product_mod (h : ℕ) (p q : Polynomial ℂ) :
    (low h p*low h q) %ₘ X^h=(p*q) %ₘ X^h := by
  have hp:=split_decomposition h p
  have hq:=split_decomposition h q
  have hd : (X^h : Polynomial ℂ) ∣ p*q-low h p*low h q := by
    refine ⟨high h p*low h q+low h p*high h q+X^h*high h p*high h q,?_⟩
    calc
      _ = (low h p+X^h*high h p)*(low h q+X^h*high h q)-low h p*low h q := by
        rw [←hp,←hq]
      _ = _ := by ring
  exact (Polynomial.modByMonic_eq_of_dvd_sub (Polynomial.monic_X_pow h) hd).symm

theorem prefix_first_product (L : Layout) (initial : ℕ → ℝ) (hMode : L.mode≠0)
    (a col : ℕ) (ha : a<L.alpha) (hc : col<L.beta) :
    prefixPolynomial L.halfPrecision (firstProduct L initial a col)=
      (∑ inner∈Finset.range L.channels,
        rowPolynomial initial L.left (twicePrecision L) (a*L.channels+inner)*
        rowPolynomial initial L.right (twicePrecision L) (col*L.channels+inner)) %ₘ X^L.halfPrecision := by
  rw [prefix_eq_low]
  simp only [firstProduct,if_neg hMode,low]
  rw [sum_modByMonic,sum_modByMonic]
  apply Finset.sum_congr rfl
  intro inner hi
  rw [left_window_low L initial a inner ha (Finset.mem_range.mp hi),
    right_window_low L initial inner col (Finset.mem_range.mp hi) hc]
  exact low_product_mod L.halfPrecision _ _

def sourceLeaf (L : Layout) (initial : ℕ → ℝ) (col : Fin L.beta) : Polynomial ℂ :=
  X^L.shift*NLABatchedModularCore.weighted
    (fun a : Fin L.alpha => originalWeight L initial a.val)
    (NLABatchedModularCore.truncatedGram L.halfPrecision (originalLeft L initial) (originalRight L initial)) col

theorem canonicalLeaf_eq_sourceLeaf (L : Layout) (initial : ℕ → ℝ)
    (hMode : L.mode≠0) (col : Fin L.beta) :
    canonicalLeaf L initial col.val=sourceLeaf L initial col := by
  unfold canonicalLeaf sourceLeaf NLABatchedModularCore.weighted NLABatchedModularCore.truncatedGram
  apply congrArg (fun p : Polynomial ℂ => X^L.shift*p)
  simp only [originalLeft,originalRight]
  symm
  calc
    _ = ∑ a : Fin L.alpha,originalWeight L initial a.val*
        ((∑ inner∈Finset.range L.channels,
          rowPolynomial initial L.left (twicePrecision L) (a.val*L.channels+inner)*
          rowPolynomial initial L.right (twicePrecision L) (col.val*L.channels+inner)) %ₘ X^L.halfPrecision) := by
      apply Finset.sum_congr rfl
      intro a _
      apply congrArg (fun p : Polynomial ℂ => originalWeight L initial a.val*(p %ₘ X^L.halfPrecision))
      exact Fin.sum_univ_eq_sum_range (fun inner =>
        rowPolynomial initial L.left (twicePrecision L) (a.val*L.channels+inner)*
        rowPolynomial initial L.right (twicePrecision L) (col.val*L.channels+inner)) L.channels
    _ = ∑ a∈Finset.range L.alpha,originalWeight L initial a*
        ((∑ inner∈Finset.range L.channels,
          rowPolynomial initial L.left (twicePrecision L) (a*L.channels+inner)*
          rowPolynomial initial L.right (twicePrecision L) (col.val*L.channels+inner)) %ₘ X^L.halfPrecision) :=
      Fin.sum_univ_eq_sum_range (fun a => originalWeight L initial a*
        ((∑ inner∈Finset.range L.channels,
          rowPolynomial initial L.left (twicePrecision L) (a*L.channels+inner)*
          rowPolynomial initial L.right (twicePrecision L) (col.val*L.channels+inner)) %ₘ X^L.halfPrecision)) L.alpha
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [prefix_first_product L initial hMode a col.val (Finset.mem_range.mp ha) col.isLt]

end NLAFFTClientBatchedCoreLeafSourceAlgebra
