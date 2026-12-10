module

/- Attributed source port of BatchedCoreStoppedSourceWork; original pinned source SHA256 fbc8462dd6bbe512252105dda2e11179090dd97b910ebca96e2ac8bc6948fa2f. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedAlgebraWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayViewFrameWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedSource
open Polynomial NLABatchedPolynomialSplit NLAFFTClientPolynomialCoefficientArrayView
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreWeightChunkModel
open NLAFFTClientBatchedCoreLeafRepackAlgebra NLAFFTClientBatchedCoreLowerSourceIdentity
open NLAFFTClientBatchedCoreHalfSwapCoefficient NLAFFTClientBatchedCoreCrossPackingCoefficient
open NLAFFTClientBatchedCoreStoppedAlgebra

theorem rows_of_words (memory : ℕ → ℝ) (base entries count : ℕ) :
    Rows memory base entries count (fun row=>rowPolynomial memory base count row) := by
  intro row hr k hk
  exact (row_coefficient memory base count row k hk).symm

theorem row_eq_of_rows (memory : ℕ → ℝ) (base entries count row : ℕ) (p : ℕ → Polynomial ℂ)
    (hp : Rows memory base entries count p) (hr : row<entries)
    (hd : (p row).degree<(count:WithBot ℕ)) : rowPolynomial memory base count row=p row := by
  apply Polynomial.ext
  intro k
  by_cases hk : k<count
  · rw [row_coefficient memory base count row k hk]
    exact hp row hr k hk
  · rw [Polynomial.coeff_eq_zero_of_degree_lt ((row_degree memory base count row).trans_le
        (by exact_mod_cast Nat.le_of_not_gt hk)),
      Polynomial.coeff_eq_zero_of_degree_lt (hd.trans_le (by exact_mod_cast Nat.le_of_not_gt hk))]

theorem channel_indices (a g t : ℕ) :
    (a*(2*g)+t)%2=t%2 ∧ (a*(2*g)+t)/2=a*g+t/2 := by
  have he : a*(2*g)=2*(a*g) := by ring
  rw [he]
  omega

theorem flat_left_entry (memory : ℕ → ℝ) (base g h a t : ℕ) :
    leftChild h (fun row=>rowPolynomial memory base (2*h) row) (a*(2*g)+t)=
      flatLeft h (fun row channel=>rowPolynomial memory base (2*h) (row*g+channel)) a t := by
  obtain ⟨hm,hd⟩:=channel_indices a g t
  simp only [leftChild,flatLeft,hm,hd]

theorem flat_right_entry (memory : ℕ → ℝ) (base g h a t : ℕ) :
    rightChild h (fun row=>rowPolynomial memory base (2*h) row) (a*(2*g)+t)=
      flatRight h (fun row channel=>rowPolynomial memory base (2*h) (row*g+channel)) a t := by
  obtain ⟨hm,hd⟩:=channel_indices a g t
  simp only [rightChild,flatRight,hm,hd]

theorem cross_left_word_identity (initial memory : ℕ → ℝ) (source output alpha g h a t : ℕ)
    (ha : a<alpha) (ht : t<2*g)
    (hp : Rows memory output (alpha*(2*g)) h
      (leftChild h (fun row=>rowPolynomial initial source (2*h) row))) :
    rowPolynomial memory output h (a*(2*g)+t)=
      flatLeft h (fun row channel=>rowPolynomial initial source (2*h) (row*g+channel)) a t := by
  have hr : a*(2*g)+t<alpha*(2*g) := by
    have hm:=Nat.mul_le_mul_right (2*g) (show a+1≤alpha by omega)
    nlinarith only [hm,ht]
  have hd:=(child_degrees (alpha*g) h (fun row=>rowPolynomial initial source (2*h) row)
    (fun row _=>row_degree initial source (2*h) row)).1
  rw [row_eq_of_rows memory output (alpha*(2*g)) h (a*(2*g)+t) _ hp hr
    (hd _ (by nlinarith only [hr])),flat_left_entry]

theorem cross_right_word_identity (initial memory : ℕ → ℝ) (source output beta g h a t : ℕ)
    (ha : a<beta) (ht : t<2*g)
    (hp : Rows memory output (beta*(2*g)) h
      (rightChild h (fun row=>rowPolynomial initial source (2*h) row))) :
    rowPolynomial memory output h (a*(2*g)+t)=
      flatRight h (fun row channel=>rowPolynomial initial source (2*h) (row*g+channel)) a t := by
  have hr : a*(2*g)+t<beta*(2*g) := by
    have hm:=Nat.mul_le_mul_right (2*g) (show a+1≤beta by omega)
    nlinarith only [hm,ht]
  have hd:=(child_degrees (beta*g) h (fun row=>rowPolynomial initial source (2*h) row)
    (fun row _=>row_degree initial source (2*h) row)).2
  rw [row_eq_of_rows memory output (beta*(2*g)) h (a*(2*g)+t) _ hp hr
    (hd _ (by nlinarith only [hr])),flat_right_entry]

theorem packed_source_ranges (L : Layout) (memory : ℕ → ℝ) (col : Fin L.beta) :
    sourcePackedLeaf L memory col=
      weightedTruncated L.alpha L.channels L.halfPrecision L.shift
        (fun a=>originalWeight L memory a)
        (fun a t=>rowPolynomial memory L.left L.halfPrecision (a*L.channels+t))
        (fun a t=>rowPolynomial memory L.right L.halfPrecision (a*L.channels+t)) col.val := by
  unfold sourcePackedLeaf weightedTruncated NLABatchedModularCore.weighted
    NLABatchedModularCore.truncatedGram packedLeft packedRight
  apply congrArg (fun p : Polynomial ℂ=>X^L.shift*p)
  calc
    _ = ∑ a : Fin L.alpha,originalWeight L memory a.val*
        ((∑ t∈Finset.range L.channels,
          rowPolynomial memory L.left L.halfPrecision (a.val*L.channels+t)*
          rowPolynomial memory L.right L.halfPrecision (col.val*L.channels+t))%ₘX^L.halfPrecision) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Fin.sum_univ_eq_sum_range (fun t=>
        rowPolynomial memory L.left L.halfPrecision (a.val*L.channels+t)*
        rowPolynomial memory L.right L.halfPrecision (col.val*L.channels+t)) L.channels]
    _ = _ := Fin.sum_univ_eq_sum_range (fun a=>originalWeight L memory a*
      ((∑ t∈Finset.range L.channels,
        rowPolynomial memory L.left L.halfPrecision (a*L.channels+t)*
        rowPolynomial memory L.right L.halfPrecision (col.val*L.channels+t))%ₘX^L.halfPrecision)) L.alpha

end NLAFFTClientBatchedCoreStoppedSource
