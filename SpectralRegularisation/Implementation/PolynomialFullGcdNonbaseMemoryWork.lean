module

public import SpectralRegularisation.Implementation.PolynomialTransformScalarWriterWork

@[expose] public section

/-! Live-prefix memory frames used to compose the outer round. -/
noncomputable section
namespace NLAPolynomialFullGcdNonbaseMemory
open Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra
open NLAPolynomialTransformScalarWriter (TransformWords)

theorem readComplex_transfer_below (oldmem newmem : ℕ → ℝ) (base count F : ℕ)
    (hBefore : base+2*count ≤ F) (hMemory : ∀ x,x < F → newmem x=oldmem x)
    (i : ℕ) (hi : i < count) : readComplex newmem base i=readComplex oldmem base i := by
  simp only [readComplex]
  rw [hMemory _ (by omega),hMemory _ (by omega)]

theorem transformWords_transfer_below (oldmem newmem : ℕ → ℝ) (base count F : ℕ)
    (T : Transform ℂ) (hBefore : base+8*count ≤ F)
    (hMemory : ∀ x,x < F → newmem x=oldmem x)
    (hWords : TransformWords oldmem base count T) : TransformWords newmem base count T := by
  rcases hWords with ⟨a,b,c,d⟩
  refine ⟨?_,?_,?_,?_⟩ <;> intro i hi
  · exact (readComplex_transfer_below oldmem newmem base count F (by omega) hMemory i hi).trans (a i hi)
  · exact (readComplex_transfer_below oldmem newmem (base+2*count) count F (by omega) hMemory i hi).trans (b i hi)
  · exact (readComplex_transfer_below oldmem newmem (base+4*count) count F (by omega) hMemory i hi).trans (c i hi)
  · exact (readComplex_transfer_below oldmem newmem (base+6*count) count F (by omega) hMemory i hi).trans (d i hi)

end NLAPolynomialFullGcdNonbaseMemory
end
