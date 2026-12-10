module

public import SpectralRegularisation.Implementation.SourceGramInverseRootWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceInverseRecoveryAlgebra
open Matrix NLASourceStructuredGramAlgebra
open scoped ComplexConjugate

/-- Both inverse identities are conclusions of the executed inverse-Gram
backend. This identity gives its displacement factors without an inverse
or rank oracle and without a numerical approximation premise. -/
theorem inverse_displacement {n w : ℕ}
    (D G K : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin n) (Fin w) ℂ) (V : Matrix (Fin w) (Fin n) ℂ)
    (hKG : K*G=1) (hGK : G*K=1) (hDisp : D*G-G*D=U*V) :
    D*K-K*D=(-K*U)*(V*K) := by
  have hSand : K*(D*G-G*D)*K=K*D-D*K := by
    calc
      _ = (K*D)*(G*K)-(K*G)*(D*K) := by noncomm_ring
      _ = K*D-D*K := by rw [hGK,hKG,Matrix.mul_one,Matrix.one_mul]
  have hProduct : K*D-D*K=(K*U)*(V*K) := by
    calc
      _ = K*(D*G-G*D)*K := hSand.symm
      _ = K*(U*V)*K := by rw [hDisp]
      _ = _ := by simp only [Matrix.mul_assoc]
  calc
    _ = -(K*D-D*K) := by abel
    _ = -((K*U)*(V*K)) := by rw [hProduct]
    _ = _ := by simp only [Matrix.neg_mul]

def columnPad {n w : ℕ} (A : Matrix (Fin n) (Fin w) ℂ) : Matrix (Fin n) (Fin (w+w)) ℂ :=
  (stackRows Aᴴ 0)ᴴ

def rowPad {n w : ℕ} (B : Matrix (Fin w) (Fin n) ℂ) : Matrix (Fin (w+w)) (Fin n) ℂ :=
  stackRows B 0

/-- The actual stack-and-adjoint kernels can extend the old width-w
adjoint factors to width2w without changing their product. -/
theorem padded_product {n w : ℕ} (A : Matrix (Fin n) (Fin w) ℂ)
    (B : Matrix (Fin w) (Fin n) ℂ) : columnPad A*rowPad B=A*B := by
  rw [columnPad,rowPad,stackRows_adjoint]
  change ((fromRows Aᴴ (0 : Matrix (Fin w) (Fin n) ℂ))ᴴ).submatrix
    (Equiv.refl (Fin n)) finSumFinEquiv.symm*
    (fromRows B 0).submatrix finSumFinEquiv.symm (Equiv.refl (Fin n))=_
  rw [Matrix.submatrix_mul_equiv]
  change (fromRows Aᴴ (0 : Matrix (Fin w) (Fin n) ℂ))ᴴ*fromRows B 0=_
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.fromCols_mul_fromRows]
  simp only [Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero,Matrix.zero_mul,add_zero]

/-- Reuses the previously checked exact Gram recovery identity. The
remaining machine obligation is to materialize this ordinary product. -/
theorem recovery_inverse {n : ℕ} (Y K : Matrix (Fin n) (Fin n) ℂ)
    (hK : K*(Yᴴ*Y)=1) : (K*Yᴴ)*Y=1 ∧ Y*(K*Yᴴ)=1 :=
  NLAFastGramInverseAlgebra.gram_recovery Y K hK

end NLASourceInverseRecoveryAlgebra
