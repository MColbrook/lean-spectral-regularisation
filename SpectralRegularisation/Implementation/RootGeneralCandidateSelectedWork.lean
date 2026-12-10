module

public import SpectralRegularisation.Implementation.RootCandidateNormalizationBoundaryWork
public import SpectralRegularisation.Implementation.FFTClientResolventStoredSourceSelectionWork

@[expose] public section

/-! The proof remembers indices selected by actual maximal-entry searches
on the two adjugates. The selected matrices have independent dimensions.
These fields are a semantic interpretation of stored words. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralCandidate
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors
  NLAResolventVectorAlgebra NLAResolventVectorAccuracy NLASelectedCofactorBatchMeaning

open scoped Matrix.Norms.L2Operator

structure Selected {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ) where
  rr : Fin n → Fin r
  rc : Fin n → Fin r
  lr : Fin n → Fin s
  lc : Fin n → Fin s
  rightMax : ∀ j,maximal (rightSmall D.eigenvals (z j) D.Q D.F D.S).adjugate (rr j) (rc j)
  leftMax : ∀ j,maximal (leftSmall D.eigenvals (z j) D.Q D.F D.S).adjugate (lr j) (lc j)

theorem source_nonzero {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ) (pick : Selected D z)
    (j : Fin n) (hz : ‖z j-D.μ j‖ ≤ D.H⁻¹^(60*n)) :
    sourceRight D (z j) (pick.rc j)≠0 ∧ sourceLeft D (z j) (pick.lr j)≠0 ∧
      sourcePairing D (z j) (pick.rc j) (pick.lr j)≠0 := by
  have hr:=pick.rightMax j
  have hl:=pick.leftMax j
  have he:=source_resolvent_vector_accuracy D j (z j) hz (pick.rr j) (pick.rc j) (pick.lr j) (pick.lc j) hr hl
  have hv:=selected_true_eigenvectors D j (z j) hz (pick.rr j) (pick.rc j) (pick.lr j) (pick.lc j) hr hl
  have hp:=selected_true_pairing_lower D j (z j) hz (pick.rr j) (pick.rc j) (pick.lr j) (pick.lc j) hr hl
  have hR : 0 < ‖sourceRight D (D.μ j) (pick.rc j)‖ := norm_pos_iff.mpr hv.1
  have hL : 0 < ‖sourceLeft D (D.μ j) (pick.lr j)‖ := norm_pos_iff.mpr hv.2.1
  have hH : 0 < D.H := by linarith [D.H_large]
  have hP : 0 < ‖sourcePairing D (D.μ j) (pick.rc j) (pick.lr j)‖ := (pow_pos (inv_pos.mpr hH) (18*n)).trans_le hp
  have hsmall:=NLARootInitialCandidateNonzero.relative_factor_small D.dimension
  rcases he with ⟨er,el,_,_,ep,_⟩
  refine ⟨?_,?_,?_⟩
  · intro h
    rw [h,zero_sub,norm_neg] at er
    have hs:=mul_lt_mul_of_pos_right hsmall hR
    linarith
  · intro h
    rw [h,zero_sub,norm_neg] at el
    have hs:=mul_lt_mul_of_pos_right hsmall hL
    linarith
  · intro h
    rw [h,zero_sub,norm_neg] at ep
    have hs:=mul_lt_mul_of_pos_right hsmall hP
    linarith
end NLARootGeneralCandidate
end
