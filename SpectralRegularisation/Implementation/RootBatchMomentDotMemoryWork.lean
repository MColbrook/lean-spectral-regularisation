module

public import SpectralRegularisation.Implementation.RootBatchMomentMappedDotStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLAPolynomialDegree
theorem complex_read_prefix (old new : ℕ→ℝ) (bound ptr : ℕ)
    (frame : ∀ x,x<bound → new x=old x) (span : ptr+2≤bound) :
    readComplex new ptr 0=readComplex old ptr 0 := by
  apply Complex.ext <;> simp only [readComplex,Nat.mul_zero,Nat.add_zero]
  · exact frame ptr (by omega)
  · exact frame (ptr+1) (by omega)
theorem complex_read_off_pair (old new : ℕ→ℝ) (L R ptr : ℕ)
    (frame : ∀ x,x≠L → x≠L+1 → x≠R → x≠R+1 → new x=old x)
    (apartL : ptr+2≤L ∨ L+2≤ptr) (apartR : ptr+2≤R ∨ R+2≤ptr) :
    readComplex new ptr 0=readComplex old ptr 0 := by
  apply Complex.ext <;> simp only [readComplex,Nat.mul_zero,Nat.add_zero]
  · exact frame ptr (by omega) (by omega) (by omega) (by omega)
  · exact frame (ptr+1) (by omega) (by omega) (by omega) (by omega)
#print axioms complex_read_prefix
#print axioms complex_read_off_pair
end NLARootBatch.MomentConstruction
end
