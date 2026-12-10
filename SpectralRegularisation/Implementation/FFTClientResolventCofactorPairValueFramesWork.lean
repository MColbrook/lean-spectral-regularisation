module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairValueFramesWork; original source SHA256
58fc6d521192cad646b0cc445e22c64194cc8d600294d5a84de1208739e7b9d3. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairWordFramesWork
public import SpectralRegularisation.Implementation.FFTClientResolventQueryProductAlgebraWork
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorMeaningWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairValueFrames
open Matrix DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientResolventQueryProductAlgebra NLAFFTClientResolventQueryProductProgram NLAFFTClientResolventQueryCofactorFrames
open NLAFFTClientResolventCofactorPairWordFrames NLAFFTClientResolventQueryCofactorMeaning

theorem productValue_congr_prefix (onLeft : Bool)
    (n k p count queries lambda K L R row col node bound : ℕ) (memory original : ℕ→ℝ)
    (hrow : row < k) (hcol : col < k) (hnode : node < count)
    (hLambda : lambda+2*n ≤ bound) (hQueries : queries+2*count ≤ bound)
    (hK : K+2*productRows onLeft n k*p ≤ bound) (hL : L+2*p*productCols onLeft n k ≤ bound)
    (hR : R+2*n*k ≤ bound) (hm : ∀x,x < bound → memory x=original x) :
    productValue onLeft n k p queries lambda K L R row col node memory=
      productValue onLeft n k p queries lambda K L R row col node original := by
  cases onLeft <;> simp only [productRows,productCols,Bool.false_eq_true,↓reduceIte] at hK hL
  · simp only [productValue,NLAScalarCauchyNumeratorAlgebra.cauchySum,Bool.false_eq_true,↓reduceIte]
    apply Finset.sum_congr rfl
    intro i hi
    have hiNat : i < n := Finset.mem_range.mp hi
    rw [readComplex_before memory original R (k*n) bound (row*n+i)
        (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hR)
        (flat_index_lt k n row i hrow hiNat) hm,
      entryValue_congr_prefix n p k K L i col bound memory original hiNat hcol hK hL hm,
      readComplex_before memory original lambda n bound i hLambda hiNat hm,
      readComplex_before memory original queries count bound node hQueries hnode hm]
  · simp only [productValue,NLAScalarCauchyNumeratorAlgebra.cauchySum,↓reduceIte]
    apply Finset.sum_congr rfl
    intro i hi
    have hiNat : i < n := Finset.mem_range.mp hi
    rw [entryValue_congr_prefix k p n K L row i bound memory original hrow hiNat hK hL hm,
      readComplex_before memory original R (n*k) bound (i*k+col)
        (by simpa only [Nat.mul_assoc] using hR) (flat_index_lt n k i col hiNat hcol) hm,
      readComplex_before memory original lambda n bound i hLambda hiNat hm,
      readComplex_before memory original queries count bound node hQueries hnode hm]


theorem pencilValue_congr_prefix (onLeft : Bool)
    (n k p count queries lambda K L R row col node bound : ℕ) (memory original : ℕ→ℝ)
    (hr : row < k) (hc : col < k) (hn : node < count)
    (hl : lambda+2*n ≤ bound) (hq : queries+2*count ≤ bound)
    (hK : K+2*productRows onLeft n k*p ≤ bound) (hL : L+2*p*productCols onLeft n k ≤ bound)
    (hR : R+2*n*k ≤ bound) (hm : ∀x,x < bound → memory x=original x) :
    pencilValue onLeft n k p queries lambda K L R row col node memory=
      pencilValue onLeft n k p queries lambda K L R row col node original := by
  rw [←productValue_eq_pencilValue onLeft n k p queries lambda K L R row col node memory,
    ←productValue_eq_pencilValue onLeft n k p queries lambda K L R row col node original]
  exact productValue_congr_prefix onLeft n k p count queries lambda K L R row col node bound
    memory original hr hc hn hl hq hK hL hR hm

theorem smallMatrix_congr_prefix (onLeft : Bool)
    (n k p count queries lambda K L R node bound : ℕ) (memory original : ℕ→ℝ) (hn : node < count)
    (hl : lambda+2*n ≤ bound) (hq : queries+2*count ≤ bound)
    (hK : K+2*productRows onLeft n k*p ≤ bound) (hL : L+2*p*productCols onLeft n k ≤ bound)
    (hR : R+2*n*k ≤ bound) (hm : ∀x,x < bound → memory x=original x) :
    smallMatrix onLeft n k p queries lambda K L R node memory=
      smallMatrix onLeft n k p queries lambda K L R node original := by
  apply Matrix.ext
  intro i j
  exact congrArg (fun v : ℂ=>(if i.val=j.val then 1 else 0)-v)
    (pencilValue_congr_prefix onLeft n k p count queries lambda K L R i.val j.val node bound
      memory original i.isLt j.isLt hn hl hq hK hL hR hm)

theorem selected_source_output_congr (onLeft : Bool)
    (n k p count queries lambda K L R node output : ℕ) (source₁ source₂ memory₁ memory₂ : ℕ→ℝ)
    (hMatrix : smallMatrix onLeft n k p queries lambda K L R node source₁=
      smallMatrix onLeft n k p queries lambda K L R node source₂)
    (h : SelectedVectors onLeft n k p count queries lambda K L R node output source₁ memory₁)
    (hWords : ∀i : Fin k,readComplex memory₂ output (selectedIndex onLeft count k node i.val)=
      readComplex memory₁ output (selectedIndex onLeft count k node i.val)) :
    SelectedVectors onLeft n k p count queries lambda K L R node output source₂ memory₂ := by
  intro hk
  obtain ⟨a,b,hmax,hfirst,hvalues⟩:=h hk
  rw [hMatrix] at hmax hfirst hvalues
  exact ⟨a,b,hmax,hfirst,fun i=>(hWords i).trans (hvalues i)⟩

end NLAFFTClientResolventCofactorPairValueFrames
