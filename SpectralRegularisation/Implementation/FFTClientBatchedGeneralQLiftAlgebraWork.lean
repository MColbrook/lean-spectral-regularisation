module

/- Attributed source port of BatchedGeneralQLiftAlgebraWork; original pinned source SHA256 09cbd6c3c0eab50e1d4357dd54fbe4f4ca592b075786f90745c2dfa791143217. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQLiftDataWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreArbitraryOrderIdentityWork
public import SpectralRegularisation.Implementation.FFTClientBatchedRowReverseExecutionWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedSourceWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedGeneralQLiftAlgebra
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientBatchedGeneralQLiftData NLABatchedGeneralQOrderLift
open NLAFFTClientBatchedCoreHalfSwapCoefficient NLAFFTClientPolynomialCoefficientArrayView
open scoped BigOperators

def lowSum (L : Layout) (initial : ℕ → ℝ) (col : Fin L.rhs) : Polynomial ℂ:=
  ∑ a : Fin L.width,rowPolynomial initial L.weights L.n a.val*
    ((rowPolynomial initial L.left (truncation L.n) a.val*
      rowPolynomial initial L.right L.n col.val)%ₘX^(truncation L.n))

def quotientModel (L : Layout) (initial : ℕ → ℝ) (col : Fin L.rhs) : Polynomial ℂ:=
  (NLANewtonReciprocal.truncate (quotientCount L.n) (lowSum L initial col)).reflect (quotientCount L.n-1)

theorem rows_prefix_transfer (before after : ℕ → ℝ) (base rows count cap : ℕ) (p : ℕ → Polynomial ℂ)
    (hRows : Rows before base rows count p) (hEnd : base+2*(rows*count) ≤ cap)
    (hPrefix : ∀ z,z<cap → after z=before z) : Rows after base rows count p := by
  intro row hr k hk
  have hm:=Nat.mul_le_mul_right count (show row+1≤rows by omega)
  have he : base+2*(row*count+k+1)≤cap:=by nlinarith only [hEnd,hm,hk]
  exact (NLAFFTClientPolynomialArrayViewFrame.readComplex_prefix before after base (row*count+k) cap hPrefix he).trans
    (hRows row hr k hk)

theorem padded_source (L : Layout) (initial memory : ℕ → ℝ)
    (hU : L.weights+2*(L.width*L.n) ≤ L.base)
    (hPrefix : ∀ z,z<L.base → memory z=initial z)
    (hV : Rows memory (leftBase L) L.width (order L.n)
      (fun row=>X^(gap L.n)*rowPolynomial initial L.left (truncation L.n) row))
    (hW : Rows memory (rightBase L) L.rhs (order L.n)
      (fun row=>rowPolynomial initial L.right L.n row)) (col : Fin L.rhs) :
    NLAFFTClientBatchedCoreArbitraryOrderIdentity.resultPolynomial (coreLayout L) memory col=
      X^(gap L.n)*lowSum L initial col := by
  let U : Fin L.width → Polynomial ℂ:=fun a=>rowPolynomial initial L.weights L.n a.val
  let V : Fin L.width → Polynomial ℂ:=fun a=>rowPolynomial initial L.left (truncation L.n) a.val
  let W : Fin L.rhs → Polynomial ℂ:=fun j=>rowPolynomial initial L.right L.n j.val
  have hShift:=weighted_shift L.n U V W col
  change (∑ a : Fin L.width,rowPolynomial memory L.weights L.n a.val*
    ((rowPolynomial memory (leftBase L) (order L.n) a.val*
      rowPolynomial memory (rightBase L) (order L.n) col.val)%ₘX^(order L.n)))=_
  calc
    _=∑ a : Fin L.width,U a*((X^(gap L.n)*V a*W col)%ₘX^(order L.n)) := by
      apply Finset.sum_congr rfl
      intro a _
      have hu:=NLAFFTClientPolynomialArrayViewFrame.row_prefix initial memory L.weights L.width L.n a.val
        L.base hPrefix hU a.isLt
      have hv:=NLAFFTClientBatchedCoreStoppedSource.row_eq_of_rows memory (leftBase L) L.width (order L.n) a.val _
        hV a.isLt (NLABatchedModularPadding.padded_degree (truncation L.n) (order L.n)
          (truncation_le L.n) (rowPolynomial initial L.left (truncation L.n) a.val) (row_degree _ _ _ _))
      have hw:=NLAFFTClientBatchedCoreStoppedSource.row_eq_of_rows memory (rightBase L) L.rhs (order L.n) col.val _
        hW col.isLt ((row_degree initial L.right L.n col.val).trans_le
          (by exact_mod_cast weight_count_le L.n))
      simpa only [hu,hv,hw,U,V,W,gap] using (rfl : U a*((X^(gap L.n)*V a*W col)%ₘX^(order L.n))=_)
    _= _ := hShift

theorem cropped_rows (L : Layout) (initial source final : ℕ → ℝ) (sourceBase output : ℕ)
    (hSource : ∀ col : Fin L.rhs,∀ k<coreCount L.n,
      readComplex source sourceBase (col.val*coreCount L.n+k)=(X^(gap L.n)*lowSum L initial col).coeff k)
    (hCopy : ∀ row<L.rhs,∀ k<quotientCount L.n,
      readComplex final output (row*quotientCount L.n+k)=
        readComplex source sourceBase (row*coreCount L.n+(gap L.n+k))) :
    Rows final output L.rhs (quotientCount L.n)
      (fun row=>if h : row<L.rhs then lowSum L initial ⟨row,h⟩ else 0) := by
  intro row hr k hk
  dsimp only
  rw [dif_pos hr,hCopy row hr k hk,hSource ⟨row,hr⟩ (gap L.n+k) (by dsimp only [coreCount];omega)]
  exact crop_shifted_coeff L.n k _

theorem reversed_quotient_rows (L : Layout) (initial before after : ℕ → ℝ) (source output : ℕ)
    (hRows : Rows before source L.rhs (quotientCount L.n)
      (fun row=>if h : row<L.rhs then lowSum L initial ⟨row,h⟩ else 0))
    (hReverse : NLAFFTClientBatchedRowReverseData.Reversed before after source output L.rhs (quotientCount L.n)) :
    ∀ col : Fin L.rhs,∀ k<quotientCount L.n,
      readComplex after output (col.val*quotientCount L.n+k)=(quotientModel L initial col).coeff k := by
  intro col k hk
  have ht : Rows before source L.rhs (quotientCount L.n)
      (fun row=>NLANewtonReciprocal.truncate (quotientCount L.n)
        (if h : row<L.rhs then lowSum L initial ⟨row,h⟩ else 0)) := by
    intro row hr i hi
    rw [NLANewtonReciprocal.truncate_coeff_below _ _ i hi]
    exact hRows row hr i hi
  have he:=NLAFFTClientBatchedCoreStoppedSource.row_eq_of_rows before source L.rhs (quotientCount L.n) col.val _ ht col.isLt
    (NLANewtonReciprocal.truncate_degree _ _)
  have h:=hReverse col.val col.isLt k hk
  change readComplex after output (col.val*quotientCount L.n+k)=
    ((rowPolynomial before source (quotientCount L.n) col.val).reflect (quotientCount L.n-1)).coeff k at h
  rw [he] at h
  simpa only [dif_pos col.isLt,quotientModel] using h

end NLAFFTClientBatchedGeneralQLiftAlgebra
