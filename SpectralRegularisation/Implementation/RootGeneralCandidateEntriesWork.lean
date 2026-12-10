module

public import SpectralRegularisation.Implementation.RootInitialCandidateAlgebraWork

@[expose] public section

/-! General-rank entry formulas for actual selected cofactor columns and rows.
Both are ordinary matrix identities. The stored right cofactor has one
column per query and the stored left cofactor has one row per query. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralCandidate
open Matrix DeterministicSpectralRegularisation NLAFFTClientStoredCandidateAlgebra
  NLAResolventVectorAlgebra NLAResolventTrueVectors NLAResolventVectorAccuracy

theorem right_entry {n r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ)
    (C : Matrix (Fin r) (Fin n) ℂ) (cols : Fin n → Fin r)
    (hc : ∀ k j,C k j=(rightSmall D.eigenvals (z j) D.Q D.F D.S).adjugate k (cols j)) (i j : Fin n) :
    rightCandidate D.eigenvals z D.Q C D.X₀ i j=sourceRight D (z j) (cols j) i 0 := by
  have hc' : columnAt C j=adjugateColumn (rightSmall D.eigenvals (z j) D.Q D.F D.S) (cols j) := by
    ext a b
    exact hc a j
  rw [right_candidate_entry,hc']
  rfl

theorem left_entry {n r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ)
    (U : Matrix (Fin n) (Fin s) ℂ) (rows : Fin n → Fin s)
    (hu : ∀ i k,U i k=(leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (rows i) k) (i j : Fin n) :
    leftCandidate D.eigenvals z U D.Sᴴ D.W₀ i j=sourceLeft D (z i) (rows i) 0 j := by
  have hu' : rowAt U i=adjugateRow (leftSmall D.eigenvals (z i) D.Q D.F D.S) (rows i) := by
    ext a b
    exact hu i b
  rw [left_candidate_entry,hu']
  rfl

end NLARootGeneralCandidate
end
