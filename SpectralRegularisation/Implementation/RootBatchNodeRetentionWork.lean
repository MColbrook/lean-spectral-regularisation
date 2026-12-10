module

public import SpectralRegularisation.Implementation.RootBatchMarkedGainWork
public import SpectralRegularisation.Implementation.RootBatchEntryRootsWork

@[expose] public section

/-! A batch begins with a current spectrum disjoint from its stored
reference poles. The quantitative trial inequality for every pole then
forces separation after the selected perturbation. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLAResolventTrueVectors Polynomial
open scoped BigOperators

theorem old_node_eval_lower {n r s : ℕ} (D : SourceData n r s) (j : Fin n) :
    D.H⁻¹^n≤‖D.B.charpoly.eval (D.eigenvals j)‖ := by
  have hp : 0<D.H:=by linarith [D.H_large]
  have dist (i : Fin n) : D.H⁻¹≤‖D.eigenvals j-D.μ i‖:=by
    rw [norm_sub_rev]
    exact (inv_le_comm₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (D.away i j))) hp).mp (D.referenceDistances i j)
  rw [D.factor,eval_prod,norm_prod]
  simp only [eval_sub,eval_X,eval_C]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun _ : Fin n=>D.H⁻¹)
      (g:=fun i=>‖D.eigenvals j-D.μ i‖) (fun _ _=>(inv_pos.mpr hp).le) (fun i _=>dist i))

theorem trial_keeps_old_nodes {n r s : ℕ} (D : SourceData n r s) (q : Polynomial ℂ)
    (Bnew : CMatrix n) (t : ℂ) (denom : ℝ) (dpos : 0<denom)
    (chars : Bnew.charpoly=D.B.charpoly-C t*q)
    (safe : ∀ j, ‖D.B.charpoly.eval (D.eigenvals j)‖/denom ≤
      ‖D.B.charpoly.eval (D.eigenvals j)-t*q.eval (D.eigenvals j)‖) :
    (∀ j,D.H⁻¹^n/denom≤‖Bnew.charpoly.eval (D.eigenvals j)‖) ∧
    (∀ ξ : ℂ,Bnew.charpoly.IsRoot ξ → ∀ j,ξ≠D.eigenvals j) := by
  have lower (j : Fin n) : D.H⁻¹^n/denom≤‖Bnew.charpoly.eval (D.eigenvals j)‖:=by
    rw [chars,eval_sub,eval_mul,eval_C]
    exact (div_le_div_of_nonneg_right (old_node_eval_lower D j) dpos.le).trans (safe j)
  refine ⟨lower,?_⟩
  intro ξ root j eq
  subst ξ
  have h:=lower j
  rw [show Bnew.charpoly.eval (D.eigenvals j)=0 from root,norm_zero] at h
  have pos : 0<D.H⁻¹^n/denom:=div_pos (pow_pos (inv_pos.mpr (by linarith [D.H_large])) _) dpos
  exact (not_lt_of_ge h) pos

end NLARootBatch
end
