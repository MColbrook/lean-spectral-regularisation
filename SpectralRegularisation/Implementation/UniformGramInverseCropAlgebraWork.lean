module

public import SpectralRegularisation.Implementation.UniformGramInverseRootSetupWork

@[expose] public section

noncomputable section
namespace NLAUniformGramInverseCropAlgebra
open Matrix DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
open NLAIdentityPaddingRefinement NLAPositiveGramSchur NLAFixedRankMatrixRecursion

def leadingMatrix {n N : ℕ} (h : n ≤ N) (K : CMatrix N) : CMatrix n :=
  K.submatrix (Fin.castLE h) (Fin.castLE h)

theorem leading_readMatrix (memory : ℕ → ℝ) (base n N : ℕ) (h : n ≤ N) :
    readBlock memory base N n 0 0 = leadingMatrix h (readMatrix memory base N) := by
  ext i j
  simp [readBlock,readMatrix,leadingMatrix,Matrix.submatrix]

theorem crop_padded_inverse (n N : ℕ) (h : n ≤ N) (A : CMatrix n) (K : CMatrix N)
    (hLeft : K*paddedIdentity n N h A = 1) :
    leadingMatrix h K*A = 1 ∧ A*leadingMatrix h K = 1 := by
  let e := paddingEquiv n N h
  let Q := K.submatrix e e
  have hIdentity : (paddedIdentity n N h A).submatrix e e = Matrix.fromBlocks A 0 0 1 := by
    ext i j
    simp [paddedIdentity,e,Matrix.submatrix]
  have hProduct : Q*Matrix.fromBlocks A 0 0 1 = 1 := by
    have hp := congrArg (fun M : CMatrix N => M.submatrix e e) hLeft
    rw [←Matrix.submatrix_mul_equiv K (paddedIdentity n N h A) e e e,hIdentity] at hp
    have hOneFull : (1 : CMatrix N).submatrix e e = 1 := by
      ext i j
      simp [Matrix.submatrix,Matrix.one_apply]
    rw [hOneFull] at hp
    exact hp
  have hBlock := congrArg (fun M : Matrix (Fin n ⊕ Fin (N-n)) (Fin n ⊕ Fin (N-n)) ℂ => M.toBlocks₁₁) hProduct
  rw [←Matrix.fromBlocks_toBlocks Q,Matrix.fromBlocks_multiply] at hBlock
  have hQ : Q.toBlocks₁₁ = leadingMatrix h K := by
    ext i j
    simp [Q,e,leadingMatrix,paddingEquiv,Matrix.toBlocks₁₁,Matrix.submatrix]
    congr 1 <;> apply Fin.ext <;> rfl
  have hOne : (1 : Matrix (Fin n ⊕ Fin (N-n)) (Fin n ⊕ Fin (N-n)) ℂ).toBlocks₁₁ = 1 := by
    ext i j
    simp [Matrix.toBlocks₁₁,Matrix.one_apply]
  have hInv : leadingMatrix h K*A = 1 := by
    simpa only [Matrix.toBlocks_fromBlocks₁₁,Matrix.mul_zero,add_zero,hQ,hOne] using hBlock
  exact ⟨hInv,mul_eq_one_comm.1 hInv⟩

end NLAUniformGramInverseCropAlgebra
