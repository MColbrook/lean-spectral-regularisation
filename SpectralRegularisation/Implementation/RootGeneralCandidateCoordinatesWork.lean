module

public import SpectralRegularisation.Implementation.RootGeneralCandidateEntriesWork

@[expose] public section

/-! Entrywise Cauchy representation of the normalized candidate in the old
basis. The generator width is the actual right rank. Both the sign and
orientation of its displacement are fixed by the denominator z_j-λ_i. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralCandidate
open DeterministicSpectralRegularisation Matrix NLAFFTClientStoredCandidateAlgebra
  NLAResolventTrueVectors NLAResolventVectorAlgebra NLAResolventVectorAccuracy
  NLASourceDiagonalisationAccuracy

def coordinates {n r : ℕ} (lambda z : Fin n → ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (G : Matrix (Fin r) (Fin n) ℂ) : CMatrix n :=
  (cauchyMatrix z lambda G.transpose Q.transpose).transpose

theorem coordinates_entry {n r : ℕ} (lambda z : Fin n → ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (G : Matrix (Fin r) (Fin n) ℂ) (i j : Fin n) :
    coordinates lambda z Q G i j=(Q*G) i j/(z j-lambda i) := by
  change (G.transpose*Q.transpose) j i/(z j-lambda i)=_
  rw [←Matrix.transpose_mul]
  rfl

theorem coordinates_displacement {n r : ℕ} (lambda z : Fin n → ℂ)
    (Q : Matrix (Fin n) (Fin r) ℂ) (G : Matrix (Fin r) (Fin n) ℂ)
    (apart : ∀ i j,z j≠lambda i) :
    diagonal lambda*coordinates lambda z Q G-coordinates lambda z Q G*diagonal z= -(Q*G) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,coordinates_entry,Matrix.neg_apply]
  field_simp [sub_ne_zero.mpr (apart i j)]
  <;> ring

theorem basis_coordinates {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ) (C : Choices D z)
    (G : Matrix (Fin r) (Fin n) ℂ)
    (g : ∀ k j,G k j=(rightSmall D.eigenvals (z j) D.Q D.F D.S).adjugate k (C.rightCol j)/(C.estimate j : ℂ)) :
    candidateBasis C=D.X₀*coordinates D.eigenvals z D.Q G := by
  have eqc (j : Fin n) : columnAt G j=(C.estimate j : ℂ)⁻¹ •
      adjugateColumn (rightSmall D.eigenvals (z j) D.Q D.F D.S) (C.rightCol j) := by
    apply Matrix.ext
    intro k l
    simpa only [columnAt,adjugateColumn,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm] using g k j
  have mat : rightCandidate D.eigenvals z D.Q G D.X₀=D.X₀*coordinates D.eigenvals z D.Q G := by
    unfold rightCandidate coordinates
    rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  rw [←mat]
  apply Matrix.ext
  intro i j
  rw [right_candidate_entry,eqc,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]
  change _ / (C.estimate j : ℂ)= (C.estimate j : ℂ)⁻¹ * _
  rw [div_eq_mul_inv,mul_comm]
  rfl

end NLARootGeneralCandidate
end
