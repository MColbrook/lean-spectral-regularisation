module

public import SpectralRegularisation.Implementation.RootBatchQRSelectedScaleBothNormsWork
public import SpectralRegularisation.Implementation.RootGeneralCandidatePairWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLAResolventVectorAccuracy NLAResolventTrueVectors NLAResolventVectorAlgebra NLARootGeneralCandidate
open scoped Matrix.Norms.L2Operator
def actualTargetNorm {n r s:ℕ} (D:SourceData n r s) (x:ℂ) (right:Fin r) (left:Fin s) (side:Bool):ℝ:=
 if side then ‖sourceLeft D x left‖ else ‖sourceRight D x right‖
theorem matched_selected_norm_parameters {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (pick:Selected D z) (i:Fin n)
    (near:‖z i-D.μ i‖≤D.H⁻¹^(60*n)) (h:ℕ) (cap:D.H≤(2:ℝ)^h) (side:Bool) (word:ℝ):
    let N:=actualTargetNorm D (D.μ i) (pick.rc i) (pick.lr i) side
    let V:=actualTargetNorm D (z i) (pick.rc i) (pick.lr i) side
    19*V^2/20≤word → word≤21*V^2/20 →
    0<N ∧ (399*N/400≤V ∧ V≤401*N/400) ∧ (1/2:ℝ)^(h*(8*n)+2)<lowerLength (Real.sqrt word):=by
  intro N V wl wh
  have H:0<D.H:=by linarith only [D.H_large]
  have range:=selected_true_vector_norm_lower D i (z i) near (pick.rr i) (pick.rc i) (pick.lr i) (pick.lc i) (pick.rightMax i) (pick.leftMax i)
  have disk:=source_disk_vector_caps D i (D.μ i) (pick.rc i) (pick.lr i) (by simp;positivity)
  have inc : D.H^(6*n)≤D.H^(8*n):=pow_le_pow_right₀ (by linarith only [D.H_large]) (by omega)
  have err:=source_resolvent_vector_accuracy D i (z i) near (pick.rr i) (pick.rc i) (pick.lr i) (pick.lc i) (pick.rightMax i) (pick.leftMax i)
  have floors : D.H⁻¹^(8*n)≤N ∧ N≤D.H^(8*n) ∧ (399*N/400≤V ∧ V≤401*N/400):=by
    cases side
    · exact ⟨range.1,disk.1.trans inc,computed_norm_window D.dimension (norm_nonneg _) err.2.2.1⟩
    · exact ⟨range.2,disk.2.1.trans inc,computed_norm_window D.dimension (norm_nonneg _) err.2.2.2.1⟩
  obtain ⟨lo,hi,close⟩:=floors
  have np:0<N:=(by positivity:0<D.H⁻¹^(8*n)).trans_le lo
  have vp:0<V:=by linarith only [close.1,np]
  have wp:0<word:=(by positivity:0<19*V^2/20).trans_le wl
  have rp:0<Real.sqrt word:=Real.sqrt_pos.mpr wp
  have sq:=Real.sq_sqrt wp.le
  obtain ⟨below,above⟩:=true_scale_window N (Real.sqrt word) V np.le rp vp.le close word ⟨wl,wh⟩
    (by rw [sq];linarith) (by rw [sq];linarith)
  exact ⟨np,close,scale_span_from_envelope _ _ _ _ H cap (by linarith only [below,lo]) (by linarith only [above,hi])⟩
end NLARootBatch.Packed
end
