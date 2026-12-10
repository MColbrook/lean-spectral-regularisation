module

/- Attributed actual stored-vector consumer port of StoredCandidateAlgebraWork; original
strict source SHA256 7c20c1447ad8bce0f6e895cee45494bb4f223e8c2c253496d27602d68c0b0725.
Actual Cauchy calls use the proved fixed32-capable quotient-FFT backend; internal K is
explicit>=32. All runtime n/r/s, source spans, node injectivities/Away, physical values and
original prefix-only memory/REAL41/Nat58500 frames are retained. Returned scratchStart is
not an above-scratch end bound. -/
public import SpectralRegularisation

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientStoredCandidateAlgebra
open Matrix NLAResolventVectorAlgebra
open scoped BigOperators

def cauchyMatrix {n width : ℕ} (a b : Fin n→ℂ)
    (U : Matrix (Fin n) (Fin width) ℂ) (V : Matrix (Fin width) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := fun i j=>(U*V) i j/(a i-b j)

def columnAt {n width : ℕ} (C : Matrix (Fin width) (Fin n) ℂ) (j : Fin n) :
    Matrix (Fin width) (Fin 1) ℂ := fun i _=>C i j

def rowAt {n width : ℕ} (U : Matrix (Fin n) (Fin width) ℂ) (i : Fin n) :
    Matrix (Fin 1) (Fin width) ℂ := fun _ j=>U i j

def rightCandidate {n width : ℕ} (lambda z : Fin n→ℂ)
    (Q : Matrix (Fin n) (Fin width) ℂ) (C : Matrix (Fin width) (Fin n) ℂ)
    (X₀ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (cauchyMatrix z lambda C.transpose Q.transpose*X₀.transpose).transpose

def leftCandidate {n width : ℕ} (lambda z : Fin n→ℂ)
    (U : Matrix (Fin n) (Fin width) ℂ) (SH : Matrix (Fin width) (Fin n) ℂ)
    (W₀ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  cauchyMatrix z lambda U SH*W₀

theorem cauchyMatrix_displacement {n width : ℕ} (a b : Fin n→ℂ)
    (U : Matrix (Fin n) (Fin width) ℂ) (V : Matrix (Fin width) (Fin n) ℂ)
    (hApart : ∀i j,a i≠b j) :
    diagonal a*cauchyMatrix a b U V-cauchyMatrix a b U V*diagonal b=U*V := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,cauchyMatrix]
  field_simp [sub_ne_zero.mpr (hApart i j)]

theorem right_coordinate {n width : ℕ} (lambda z : Fin n→ℂ)
    (Q : Matrix (Fin n) (Fin width) ℂ) (C : Matrix (Fin width) (Fin n) ℂ) (i j : Fin n) :
    (cauchyMatrix z lambda C.transpose Q.transpose).transpose i j=
      (NLAResolventVectorAlgebra.resolvent lambda (z j)*Q*columnAt C j) i 0 := by
  change (C.transpose*Q.transpose) j i/(z j-lambda i)=_
  unfold NLAResolventVectorAlgebra.resolvent
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.transpose_apply,Matrix.diagonal_mul,columnAt]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [div_eq_mul_inv]
  ring

theorem right_candidate_entry {n width : ℕ} (lambda z : Fin n→ℂ)
    (Q : Matrix (Fin n) (Fin width) ℂ) (C : Matrix (Fin width) (Fin n) ℂ)
    (X₀ : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    rightCandidate lambda z Q C X₀ i j=(X₀*(NLAResolventVectorAlgebra.resolvent lambda (z j)*Q*columnAt C j)) i 0 := by
  rw [rightCandidate,Matrix.transpose_mul,Matrix.transpose_transpose]
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a ha
  rw [right_coordinate]

theorem left_coordinate {n width : ℕ} (lambda z : Fin n→ℂ)
    (U : Matrix (Fin n) (Fin width) ℂ) (SH : Matrix (Fin width) (Fin n) ℂ) (i j : Fin n) :
    cauchyMatrix z lambda U SH i j=(rowAt U i*SH*NLAResolventVectorAlgebra.resolvent lambda (z i)) 0 j := by
  unfold NLAResolventVectorAlgebra.resolvent
  rw [Matrix.mul_diagonal]
  simp only [cauchyMatrix,rowAt,Matrix.mul_apply,div_eq_mul_inv]

theorem left_candidate_entry {n width : ℕ} (lambda z : Fin n→ℂ)
    (U : Matrix (Fin n) (Fin width) ℂ) (SH : Matrix (Fin width) (Fin n) ℂ)
    (W₀ : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    leftCandidate lambda z U SH W₀ i j=((rowAt U i*SH*NLAResolventVectorAlgebra.resolvent lambda (z i))*W₀) 0 j := by
  change (cauchyMatrix z lambda U SH*W₀) i j=_
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a ha
  rw [left_coordinate]

end NLAFFTClientStoredCandidateAlgebra
