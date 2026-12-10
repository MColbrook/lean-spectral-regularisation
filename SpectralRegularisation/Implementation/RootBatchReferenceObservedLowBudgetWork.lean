module

public import SpectralRegularisation.Implementation.RootBatchReferenceTrueLowCoordinatesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.MomentGeometry
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Packed
  NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision NLARootBatch.PrecisionGroups NLARootMixedQR
  NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector NLARootBatch.ExactHead
  NLARootBatch.MomentConstruction NLAResolventVectorAccuracy
open scoped Matrix.Norms.L2Operator BigOperators
theorem matched_norm_positive {n r l:ℕ}(D:SourceData n r l)(z:Fin n→ℂ)(pick:Selected D z)(i:Fin n)
    (near:‖z i-D.μ i‖≤D.H⁻¹^(60*n))(side:Bool):0<actualTargetNorm D (z i) (pick.rc i) (pick.lr i) side:=by
  let N:=actualTargetNorm D (D.μ i) (pick.rc i) (pick.lr i) side
  let V:=actualTargetNorm D (z i) (pick.rc i) (pick.lr i) side
  have H:0<D.H:=by linarith only [D.H_large]
  have lower:=selected_true_vector_norm_lower D i (z i) near (pick.rr i) (pick.rc i) (pick.lr i) (pick.lc i) (pick.rightMax i) (pick.leftMax i)
  have err:=source_resolvent_vector_accuracy D i (z i) near (pick.rr i) (pick.rc i) (pick.lr i) (pick.lc i) (pick.rightMax i) (pick.leftMax i)
  have lo:D.H⁻¹^(8*n)≤N ∧ 399*N/400≤V:=by
    cases side
    · exact ⟨lower.1,(computed_norm_window D.dimension (norm_nonneg _) err.2.2.1).1⟩
    · exact ⟨lower.2,(computed_norm_window D.dimension (norm_nonneg _) err.2.2.2.1).1⟩
  have np:0<N:=(by positivity:0<D.H⁻¹^(8*n)).trans_le lo.1
  change 0<V
  linarith only [np,lo.2]
theorem observed_low_coordinate_budget {p:Parameters} {r l j d τ:ℕ}{A base:CMatrix p.n}{a ready chosen:MachineState}
    (obs:RoundObservation p A base j a ready chosen)(flag:chosen.indices 114016=2)(D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)
    (X:D.X₀=physicalX p.n a)(W:D.W₀=physicalW p.n a)(side:Bool)(t:Fin p.n):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let P:=actualTargetNorm D (z t) (pick.rc t) (pick.lr t) side
    (∀i:Fin (p.n-d),2^orderedLevel lv (lowSortedIndex d i)≤τ) →
    ∀i:Fin (p.n-d),‖physicalCoordinates D z pick lv side t (lowSortedIndex d i)‖≤(2:ℝ)^τ*P:=by
  classical
  intro lv P small i
  let e:=sortedPermutation lv
  let y:=physicalCoordinates D z pick lv side t
  let x:=fun j:Fin p.n=>observedSource side D.X₀ D.W₀ (e j)
  let w:=fun j:Fin p.n=>observedDual side (physicalX p.n a) (physicalW p.n a) (e j)
  let q:=lowSortedIndex d i
  have dual:=observed_scaled_duals obs flag side
  have bi (u v:Fin p.n):w u (x v)=if u=v then 1 else 0:=by dsimp only [x];rw [X,W];exact dual.2.1 u v
  have eval:w q (∑j:Fin p.n,y j • x j)=y q:=by simp only [map_sum,map_smul,bi,smul_eq_mul];simp [mul_ite]
  have price:‖w q‖≤(2:ℝ)^τ:=by
    have hb:‖w q‖≤(2:ℝ)^(2^orderedLevel lv q):=by simpa only [Nat.cast_pow,Nat.cast_ofNat] using dual.2.2 q
    exact hb.trans (pow_le_pow_right₀ (by norm_num) (small i))
  have actual:‖∑j:Fin p.n,y j • x j‖=P:=by
    dsimp only [y,x]
    simp_rw [unscaled_target_coordinate]
    simpa only [div_one] using physical_target_expansion side D (z t) (pick.rc t) (pick.lr t) 1 (by norm_num) e
  change ‖y q‖≤_
  calc
    ‖y q‖=‖w q (∑j:Fin p.n,y j • x j)‖:=congrArg norm eval.symm
    _ ≤ ‖w q‖*‖∑j:Fin p.n,y j • x j‖:=(w q).le_opNorm _
    _ ≤ _:=by rw [←actual];exact mul_le_mul_of_nonneg_right price (norm_nonneg _)
end NLARootBatch.MomentGeometry
end
