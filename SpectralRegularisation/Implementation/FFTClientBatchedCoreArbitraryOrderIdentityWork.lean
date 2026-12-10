module

/- Attributed source port of BatchedCoreArbitraryOrderIdentityWork; original pinned source SHA256 d056c78df50947bd4c4e21da7fce0eff230f126f24a41ad7cbab31c8fcdd1deb. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreArbitraryPaddingWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedCanonicalWork
public import SpectralRegularisation.Implementation.BatchedModularPaddingWork

@[expose] public section

/-! Exact identity for the arrays produced by the actual padding frontend.
Rows and prefix facts are local postconditions of executed calls, not
inputs to the final ordinary-word program. Truncation precedes U. -/
noncomputable section
namespace NLAFFTClientBatchedCoreArbitraryOrderIdentity
open Polynomial NLAFFTClientPolynomialCoefficientArrayView NLAFFTClientBatchedCoreTwoProductData
open NLAFFTClientBatchedCoreArbitraryOrderData NLAFFTClientBatchedCoreHalfSwapCoefficient
open NLAFFTClientBatchedCoreLeafRepackAlgebra NLAFFTClientBatchedCoreStoppedCanonical NLAFFTClientBatchedCoreStoppedSource
open scoped BigOperators

def resultPolynomial (L : Layout) (initial : ℕ → ℝ) (col : Fin L.beta) : Polynomial ℂ :=
  ∑ a : Fin L.alpha,rowPolynomial initial L.weights L.weightCount a.val*
    ((rowPolynomial initial L.left L.halfPrecision a.val*
      rowPolynomial initial L.right L.halfPrecision col.val)%ₘX^L.halfPrecision)

theorem padded_source (L : Layout) (N : ℕ) (initial memory : ℕ → ℝ)
    (hn : L.halfPrecision ≤ N)
    (hU : L.weights+2*(L.alpha*L.weightCount) ≤ L.buffer)
    (hPrefix : ∀ z,z<L.buffer → memory z=initial z)
    (hV : Rows memory (NLAFFTClientBatchedCoreArbitraryOrderData.leftBase L) L.alpha N
      (fun row=>X^(gap L N)*rowPolynomial initial L.left L.halfPrecision row))
    (hW : Rows memory (NLAFFTClientBatchedCoreArbitraryOrderData.rightBase L N) L.beta N
      (fun row=>rowPolynomial initial L.right L.halfPrecision row)) (col : Fin L.beta) :
    sourcePackedLeaf (core L N) memory col=X^(gap L N)*resultPolynomial L initial col := by
  rw [sourcePackedLeaf_one (core L N) rfl memory col]
  change X^0*(∑ a : Fin L.alpha,rowPolynomial memory L.weights L.weightCount a.val*
    ((rowPolynomial memory (NLAFFTClientBatchedCoreArbitraryOrderData.leftBase L) N a.val*
      rowPolynomial memory (NLAFFTClientBatchedCoreArbitraryOrderData.rightBase L N) N col.val)%ₘX^N))=_
  rw [pow_zero,one_mul]
  let U : Fin L.alpha → Polynomial ℂ := fun a=>rowPolynomial initial L.weights L.weightCount a.val
  let V : Fin L.alpha → Polynomial ℂ := fun a=>rowPolynomial initial L.left L.halfPrecision a.val
  let W : Fin L.beta → Polynomial ℂ := fun j=>rowPolynomial initial L.right L.halfPrecision j.val
  have hPow : (X^(gap L N):Polynomial ℂ)*X^L.halfPrecision=X^N := by
    rw [←pow_add,padding_shift L N hn]
  have hShift:=congrFun (NLABatchedModularPadding.weighted_shifted_remainders
    (gap L N) (X^L.halfPrecision) U V W (Polynomial.monic_X_pow L.halfPrecision)) col
  rw [hPow] at hShift
  change (∑ a : Fin L.alpha,rowPolynomial memory L.weights L.weightCount a.val*
    ((rowPolynomial memory (NLAFFTClientBatchedCoreArbitraryOrderData.leftBase L) N a.val*
      rowPolynomial memory (NLAFFTClientBatchedCoreArbitraryOrderData.rightBase L N) N col.val)%ₘX^N))=X^(gap L N)*resultPolynomial L initial col
  calc
    _ = ∑ a : Fin L.alpha,U a*((X^(gap L N)*V a*W col)%ₘX^N) := by
      apply Finset.sum_congr rfl
      intro a _
      have hu:=NLAFFTClientPolynomialArrayViewFrame.row_prefix initial memory L.weights L.alpha L.weightCount
        a.val L.buffer hPrefix hU a.isLt
      have hv:=row_eq_of_rows memory (NLAFFTClientBatchedCoreArbitraryOrderData.leftBase L) L.alpha N a.val _ hV a.isLt
        (NLABatchedModularPadding.padded_degree L.halfPrecision N hn
          (rowPolynomial initial L.left L.halfPrecision a.val) (row_degree _ _ _ _))
      have hw:=row_eq_of_rows memory (NLAFFTClientBatchedCoreArbitraryOrderData.rightBase L N) L.beta N col.val _ hW col.isLt
        ((row_degree initial L.right L.halfPrecision col.val).trans_le (by exact_mod_cast hn))
      rw [hu,hv,hw]
    _ = _ := hShift

theorem cropped_result (L : Layout) (N : ℕ) (initial source final : ℕ → ℝ)
    (hSource : ∀ col : Fin L.beta,∀ k<L.outputCount+gap L N,
      NLAPolynomialDegree.readComplex source (core L N).output
        (col.val*(L.outputCount+gap L N)+k)=
          (X^(gap L N)*resultPolynomial L initial col).coeff k)
    (hCopy : ∀ row<L.beta,∀ k<L.outputCount,
      NLAPolynomialDegree.readComplex final (finalBase L N) (row*L.outputCount+k)=
        NLAPolynomialDegree.readComplex source (core L N).output
          (row*(L.outputCount+gap L N)+(gap L N+k))) :
    ∀ col : Fin L.beta,∀ k<L.outputCount,
      NLAPolynomialDegree.readComplex final (finalBase L N) (col.val*L.outputCount+k)=
        (resultPolynomial L initial col).coeff k := by
  intro col k hk
  rw [hCopy col.val col.isLt k hk,hSource col (gap L N+k) (by omega),Polynomial.coeff_X_pow_mul']
  rw [if_pos (by omega : gap L N ≤ gap L N+k)]
  simp only [Nat.add_sub_cancel_left]

end NLAFFTClientBatchedCoreArbitraryOrderIdentity
