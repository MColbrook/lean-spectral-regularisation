module

/- Attributed source port of CauchyDenseWordFrameWork; original pinned source SHA256 c24aa67f4a3c3632a41f4841a7b1800cb205f0ac8292e7280ebf314913e91655. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseTransposeStagesWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientSourceWork

@[expose] public section

namespace NLAFFTClientCauchyDenseWordFrame
open NLAPolynomialDegree

theorem before_word (s t : ℕ → ℝ) (limit source i : ℕ)
 (hm : ∀ x,x<limit → t x=s x) (hi : source+2*(i+1) ≤ limit) :
 readComplex t source i=readComplex s source i := by
 unfold readComplex
 rw [hm _ (by omega),hm _ (by omega)]

theorem outside_word (s t : ℕ → ℝ) (source count output words i : ℕ)
 (hm : ∀ x,(x<output ∨ output+words ≤ x) → t x=s x)
 (hs : source+2*count ≤ output ∨ output+words ≤ source) (hi : i<count) :
 readComplex t source i=readComplex s source i := by
 unfold readComplex
 have h0 : source+2*i<output ∨ output+words ≤ source+2*i := by
  rcases hs with hs|hs
  · left;omega
  · right;omega
 have h1 : source+2*i+1<output ∨ output+words ≤ source+2*i+1 := by
  rcases hs with hs|hs
  · left;omega
  · right;omega
 rw [hm _ h0,hm _ h1]

theorem copied_word (s t : ℕ → ℝ) (source output count i : ℕ)
 (hm : ∀ z,z<2*count → t (output+z)=s (source+z)) (hi : i<count) :
 readComplex t output i=readComplex s source i := by
 unfold readComplex
 rw [hm (2*i) (by omega)]
 have h:=hm (2*i+1) (by omega)
 simpa only [Nat.add_assoc] using congrArg (fun x : ℝ=>Complex.mk (s (source+2*i)) x) h

theorem gather_complexWord (memory : ℕ → ℝ) (source i : ℕ) :
 NLAToomStridedGather.complexWord memory source i=readComplex memory source i := by rfl

theorem prefix_transitive (s t u : ℕ → ℝ) (limit : ℕ)
 (hst : ∀ x,x<limit → t x=s x) (htu : ∀ x,x<limit → u x=t x) :
 ∀ x,x<limit → u x=s x := by
 intro x hx
 exact (htu x hx).trans (hst x hx)

end NLAFFTClientCauchyDenseWordFrame
