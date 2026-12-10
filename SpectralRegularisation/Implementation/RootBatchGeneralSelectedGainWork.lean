module

public import SpectralRegularisation.Implementation.RootBatchGeneralSelectedProjectorsWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalSignedGainWork

@[expose] public section

/-! Potential increase for the actual near-reference transform of
physical nominal sign vectors, with arbitrary rank and the original
matched true-root labels. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Gather
open WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAPolynomialProjectorBounds NLARootLocalStagePotential NLADegreeOneStationaryCount
open scoped Matrix.Norms.L2Operator

theorem gain_of_selected_marks {r s : ℕ} (p : Parameters) (D : SourceData p.n r s) (E : CMatrix p.n)
    (u v U V : EuclideanSpace ℂ (Fin p.n)) (left : ‖U-u‖≤signEps p.n p.L) (right : ‖V-v‖≤signEps p.n p.L)
    (fast : accelerated p) (S : Finset (Fin p.n)) (sz : (paperM p.n p.depth:ℝ)/25 ≤ S.card)
    (nu : ‖U‖≤1/2) (nv : ‖V‖≤1/2)
    (marks : ∀ i∈S,M p<trueRatio D i ∧ ‖polynomialProjector D.B D.μ i‖/((2:ℝ)^10*p.n)≤
      ‖projectorOverlap (polynomialProjector D.B D.μ i) (fun j=>U j) (fun j=>V j)‖)
    (A : ℕ) (c τ : ℂ) (phase : PhaseChoice p ⟨D.B,E⟩ (rankDirection u v) (rankDirection U V) A c τ) :
    potential p (phasePoint p ⟨D.B,E⟩ (rankDirection u v) (rankDirection U V) τ)≥
      potential p ⟨D.B,E⟩+(paperM p.n p.depth:ℝ)/25 ∧
    frob (((p.radius:ℂ)*τ) • rankDirection u v-((p.radius:ℂ)*τ) • rankDirection U V)≤eta p := by
  obtain ⟨P,b,e,pu,pv,project⟩:=matched_pencil D (fun j=>u j) (fun j=>v j)
  have hn : 1≤p.n:=by have:=p.order;omega
  obtain ⟨small,half⟩:=signEps_scale p.n p.L hn
  have du:=norm_sub_norm_le u U
  have dv:=norm_sub_norm_le v V
  rw [norm_sub_rev] at du dv
  have un : ‖u‖≤1:=by linarith
  have vn : ‖v‖≤1:=by linarith
  have cap:=outer_frobenius_cap (fun j=>U j) (fun j=>V j) (show ‖U‖≤1 by linarith) (show ‖V‖≤1 by linarith)
  have good (i : Fin p.n) (hi : i∈S) : 4*nearestGap P.eigenvals i<
      (p.radius/16)*‖projectorOverlap (basisProjector P.X P.W i) P.u P.v‖:=by
    obtain ⟨large,sign⟩:=marks i hi
    have robust:=evaluation_margin hn _ u v U V _ left right un (by linarith : ‖V‖≤1) small sign
    rw [e,project i,pu,pv]
    apply flag_implies_marked p (estimate:=4*trueRatio D i)
      (nearestGap_positive_attained_minimum D.μ (current_roots_injective D) i (fin_has_other_index p.order i)).1
      (by rfl) (by linarith) robust
  have gain:=batch_gain p fast P E _ S A c τ (by simpa only [pu] using un) (by simpa only [pv] using vn)
    cap sz good (by simpa only [b,pu,pv,rankDirection] using phase)
  refine ⟨?_,phase_mismatch p ⟨D.B,E⟩ _ _ _ _ A c τ phase left right un nv⟩
  simpa only [b,pu,pv,rankDirection] using gain

end NLARootBatch.Gather
end
