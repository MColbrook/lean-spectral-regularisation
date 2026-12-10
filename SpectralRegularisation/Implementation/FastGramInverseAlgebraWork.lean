module

public import SpectralRegularisation.Implementation.PositiveGramSchurWork

@[expose] public section

noncomputable section
namespace NLAFastGramInverseAlgebra
open Matrix DeterministicSpectralRegularisation NLAStructuredCorrection NLAPositiveGramSchur
open scoped ComplexConjugate Matrix.Norms.L2Operator ComplexOrder

/-- The scalar leaf computes this reciprocal by guarded ordinary divisions. -/
def scalarReciprocal (A : CMatrix 1) : CMatrix 1 := fun _ _ => (A 0 0)⁻¹

theorem scalar_pivot_nonzero (A : CMatrix 1) (hA : A.PosDef) : A 0 0 ≠ 0 :=
  ne_of_gt (hA.diag_pos (i := 0))

theorem scalarReciprocal_correct (A : CMatrix 1) (hA : A.PosDef) :
    scalarReciprocal A*A = 1 ∧ A*scalarReciprocal A = 1 := by
  have hz := scalar_pivot_nonzero A hA
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [scalarReciprocal,Matrix.mul_apply,hz]

theorem scalarReciprocal_eq_inverse (A : CMatrix 1) (hA : A.PosDef) :
    scalarReciprocal A = A⁻¹ :=
  left_inverse_unique A (scalarReciprocal A) hA (scalarReciprocal_correct A hA).1

/-- Explicit straight-line assembly after the two recursive inversions.
P=K*B, Q=C*K and S=D-Q*B are computed before the second recursion;
U=P*T, V=T*Q and W=U*Q are computed after it. Exactly six products occur. -/
def assembleInverse {m n : ℕ} (K : CMatrix m)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ) (T : CMatrix n) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
  let P := K*B
  let Q := C*K
  let U := P*T
  let V := T*Q
  let W := U*Q
  Matrix.fromBlocks (K+W) (-U) (-V) T

theorem assembleInverse_eq_schur {m n : ℕ} (K : CMatrix m)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ) (T : CMatrix n) :
    assembleInverse K B C T = schurBlockInverse K B C T := by
  simp only [assembleInverse,schurBlockInverse_blocks,Matrix.mul_assoc]

/-- A lower-level exact inverse trace supplies hKM. Positive definiteness
then proves the next actual recursive input positive; no Schur oracle occurs. -/
theorem next_pivot_positive {m n : ℕ} (M K : CMatrix m)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ) (D : CMatrix n)
    (hA : (Matrix.fromBlocks M B C D).PosDef) (hKM : K*M = 1) :
    M.PosDef ∧ (D-(C*K)*B).PosDef := by
  have hM := left_principal_posDef M B C D hA
  have hK := left_inverse_unique M K hM hKM
  rw [hK]
  exact schur_posDef M B C D hA

theorem assembleInverse_correct {m n : ℕ} (M K : CMatrix m)
    (B : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin n) (Fin m) ℂ) (D T : CMatrix n)
    (hKM : K*M = 1) (hTS : T*(D-(C*K)*B) = 1) :
    assembleInverse K B C T * Matrix.fromBlocks M B C D = 1 ∧
      Matrix.fromBlocks M B C D * assembleInverse K B C T = 1 := by
  rw [assembleInverse_eq_schur]
  exact schurBlockInverse_correct M K B C D T hKM hTS

/-- Exact inversion of the actual Gram matrix recovers an inverse of A.
The final operation is one ordinary matrix multiplication by Aᴴ. -/
theorem gram_recovery {n : ℕ} (A K : CMatrix n) (hK : K*(Aᴴ*A) = 1) :
    (K*Aᴴ)*A = 1 ∧ A*(K*Aᴴ) = 1 := by
  have hLeft : (K*Aᴴ)*A = 1 := by simpa only [Matrix.mul_assoc] using hK
  exact ⟨hLeft,mul_eq_one_comm.1 hLeft⟩

def identityPad (n extra : ℕ) (A : CMatrix n) : CMatrix (n+extra) :=
  mergeMatrix n extra (Matrix.fromBlocks A 0 0 1)

theorem identityPad_isUnit (n extra : ℕ) (A : CMatrix n) (hA : IsUnit A) :
    IsUnit (identityPad n extra A) := by
  letI := hA.invertible
  have hLeft := Matrix.inv_mul_of_invertible A
  have hRight := Matrix.mul_inv_of_invertible A
  let B := identityPad n extra A⁻¹
  refine ⟨⟨identityPad n extra A,B,?_,?_⟩,rfl⟩
  · dsimp only [identityPad,B]
    rw [merge_mul]
    simp only [Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
      hRight,one_mul,Matrix.fromBlocks_one,merge_one]
  · dsimp only [identityPad,B]
    rw [merge_mul]
    simp only [Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
      hLeft,one_mul,Matrix.fromBlocks_one,merge_one]

theorem identityPad_gram_posDef (n extra : ℕ) (A : CMatrix n) (hA : IsUnit A) :
    ((identityPad n extra A)ᴴ*identityPad n extra A).PosDef :=
  gram_posDef _ (identityPad_isUnit n extra A hA)

theorem split_mul (m n : ℕ) (A B : CMatrix (m+n)) :
    splitMatrix m n (A*B) = splitMatrix m n A*splitMatrix m n B := by
  exact (Matrix.submatrix_mul_equiv A B finSumFinEquiv finSumFinEquiv finSumFinEquiv).symm

theorem split_one (m n : ℕ) : splitMatrix m n (1 : CMatrix (m+n)) = 1 := by
  ext i j
  simp [splitMatrix,Matrix.submatrix,Matrix.one_apply]

theorem split_identityPad (n extra : ℕ) (A : CMatrix n) :
    splitMatrix n extra (identityPad n extra A) = Matrix.fromBlocks A 0 0 1 := by
  ext i j
  simp [splitMatrix,identityPad,mergeMatrix,Matrix.submatrix]

/-- Cropping the leading block of the padded inverse recovers the exact
original inverse, including the empty original dimension. -/
theorem identityPad_crop_correct (n extra : ℕ) (A : CMatrix n) (K : CMatrix (n+extra))
    (hLeft : K*identityPad n extra A = 1) :
    (splitMatrix n extra K).toBlocks₁₁*A = 1 ∧
      A*(splitMatrix n extra K).toBlocks₁₁ = 1 := by
  have hSplit := congrArg (splitMatrix n extra) hLeft
  rw [split_mul,split_identityPad,split_one] at hSplit
  rw [←Matrix.fromBlocks_toBlocks (splitMatrix n extra K),Matrix.fromBlocks_multiply] at hSplit
  have hBlock := congrArg (fun G : Matrix (Fin n ⊕ Fin extra) (Fin n ⊕ Fin extra) ℂ =>
    G.toBlocks₁₁) hSplit
  have hOne : (1 : Matrix (Fin n ⊕ Fin extra) (Fin n ⊕ Fin extra) ℂ).toBlocks₁₁ = 1 := by
    ext i j
    simp [Matrix.toBlocks₁₁,Matrix.one_apply]
  have hMain : (splitMatrix n extra K).toBlocks₁₁*A = 1 := by
    simpa [hOne] using hBlock
  exact ⟨hMain,mul_eq_one_comm.1 hMain⟩

end NLAFastGramInverseAlgebra
