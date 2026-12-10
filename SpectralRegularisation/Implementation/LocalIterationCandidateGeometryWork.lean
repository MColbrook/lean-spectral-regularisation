module

public import SpectralRegularisation.Implementation.LocalIterationCandidateCacheWork

@[expose] public section

/- Attributed lifetime arithmetic for the actual cofactor/vector join.
   Persistent arrays are below the next caller frontier. No bound on earlier
   FFT scratch writes, and no additional allocator premise, is asserted. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateGeometry
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationCandidateProgram
open NLAFFTClientResolventCofactorPairGeometry NLAFFTClientResolventCofactorPairWordFrames

theorem base_le_cofactorEnd (n r s S B : ℕ) : B ≤ cofactorEnd n r s S B := by
  exact (base_le_adjointEnd n s S B).trans
    ((adjointEnd_le_rightEnd 32 n r s n S B).trans
      (rightEnd_le_finalEnd 32 n r s n S B))

theorem cofactor_payloads (n r s S B : ℕ) :
    NLAFFTClientResolventCofactorPairGeometry.rightBase 32 n r s n S B+2*r*n ≤ cofactorEnd n r s S B ∧
    NLAFFTClientResolventCofactorPairGeometry.leftBase 32 n r s n S B+2*n*s ≤ cofactorEnd n r s S B := by
  constructor
  · have h:=(right_payload_end 32 n r s n S B).le.trans (rightEnd_le_finalEnd 32 n r s n S B)
    simpa only [cofactorEnd,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  · exact left_payload_before_end 32 n r s n S B

theorem adjoint_payload (n r s S B : ℕ) : B+2*s*n ≤ cofactorEnd n r s S B := by
  have h:=(adjoint_output_end n s S B).trans
    ((adjointEnd_le_rightEnd 32 n r s n S B).trans (rightEnd_le_finalEnd 32 n r s n S B))
  simpa only [cofactorEnd,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

theorem persistent_live (n r s S B : ℕ) :
    NLAFFTClientStoredCandidateGeometry.rightOutput n r s (cofactorEnd n r s S B)+2*n*n ≤ 
      compactFrontier n r s S B ∧
    NLAFFTClientStoredCandidateGeometry.leftOutput n r s (cofactorEnd n r s S B)+2*n*n ≤ 
      compactFrontier n r s S B ∧
    cofactorEnd n r s S B ≤ compactFrontier n r s S B := by
  obtain ⟨_,_,_,_,hr,hl,hb⟩:=
    NLAFFTClientStoredCandidateGeometry.persistent_bounds n r s (cofactorEnd n r s S B)
  exact ⟨hr,hl,hb⟩

theorem source_le_live (n r s S B : ℕ) : B ≤ compactFrontier n r s S B :=
  (base_le_cofactorEnd n r s S B).trans (persistent_live n r s S B).2.2

end NLALocalIterationCandidateGeometry
