module

public import SpectralRegularisation.Implementation.RootLiteralInitialRootsWork

@[expose] public section

/-! Reuse the existing source-resolvent accuracy proofs at the computed
rank-one queries. The resulting nonzero pairings are conclusions, not new
inputs to a candidate or statistics producer. Physical word identification
with these mathematical vectors remains a separate checked join. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialCandidateNonzero
open DeterministicSpectralRegularisation NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLAResolventVectorAlgebra
open scoped Matrix.Norms.L2Operator

theorem one_entry_maximum (M : Matrix (Fin 1) (Fin 1) ℂ) :
    ∀ k l,‖M k l‖ ≤ ‖M 0 0‖ := by
  intro k l
  have hk : k=0 := Subsingleton.elim _ _
  have hl : l=0 := Subsingleton.elim _ _
  subst k
  subst l
  exact le_rfl

theorem relative_factor_small {n : ℕ} (hn : 2 ≤ n) : 1/(100*(n:ℝ)^2)<1 := by
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0<100*(n:ℝ)^2 := by positivity
  apply (div_lt_one hden).2
  nlinarith

theorem nonzero_at_query {n : ℕ} (D : SourceData n 1 1) (i : Fin n) (z : ℂ)
    (hz : ‖z-D.μ i‖ ≤ D.H⁻¹^(60*n)) :
    sourceRight D z 0 ≠ 0 ∧ sourceLeft D z 0 ≠ 0 ∧ sourcePairing D z 0 0 ≠ 0 := by
  have hRight:=one_entry_maximum (rightSmall D.eigenvals z D.Q D.F D.S).adjugate
  have hLeft:=one_entry_maximum (leftSmall D.eigenvals z D.Q D.F D.S).adjugate
  have hError:=source_resolvent_vector_accuracy D i z hz 0 0 0 0 hRight hLeft
  have hEigen:=selected_true_eigenvectors D i z hz 0 0 0 0 hRight hLeft
  have hPair:=selected_true_pairing_lower D i z hz 0 0 0 0 hRight hLeft
  have hR : 0<‖sourceRight D (D.μ i) 0‖ := norm_pos_iff.mpr hEigen.1
  have hL : 0<‖sourceLeft D (D.μ i) 0‖ := norm_pos_iff.mpr hEigen.2.1
  have hH : 0<D.H := by linarith [D.H_large]
  have hP : 0<‖sourcePairing D (D.μ i) 0 0‖ :=
    (pow_pos (inv_pos.mpr hH) (18*n)).trans_le hPair
  have heps:=relative_factor_small D.dimension
  rcases hError with ⟨hEr,hEl,hNr,hNl,hEp,hNp⟩
  refine ⟨?_,?_,?_⟩
  · intro hzero
    rw [hzero,zero_sub,norm_neg] at hEr
    have hsmall:=mul_lt_mul_of_pos_right heps hR
    linarith
  · intro hzero
    rw [hzero,zero_sub,norm_neg] at hEl
    have hsmall:=mul_lt_mul_of_pos_right heps hL
    linarith
  · intro hzero
    rw [hzero,zero_sub,norm_neg] at hEp
    have hsmall:=mul_lt_mul_of_pos_right heps hP
    linarith

theorem positive_squares_at_query {n : ℕ} (D : SourceData n 1 1) (i : Fin n) (z : ℂ)
    (hz : ‖z-D.μ i‖ ≤ D.H⁻¹^(60*n)) :
    0<‖sourceRight D z 0‖^2 ∧ 0<‖sourceLeft D z 0‖^2 ∧ 0<‖sourcePairing D z 0 0‖^2 := by
  obtain ⟨hR,hL,hP⟩:=nonzero_at_query D i z hz
  exact ⟨sq_pos_of_pos (norm_pos_iff.mpr hR),sq_pos_of_pos (norm_pos_iff.mpr hL),
    sq_pos_of_pos (norm_pos_iff.mpr hP)⟩

end NLARootInitialCandidateNonzero
end
