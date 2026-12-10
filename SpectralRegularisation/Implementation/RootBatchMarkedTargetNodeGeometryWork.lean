module

public import SpectralRegularisation.Implementation.RootOldPoleMatchedSourceWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalRatioWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLASpectralBounds NLARootGeneralCandidate Polynomial
open scoped Matrix.Norms.L2Operator
theorem matched_selected_node_geometry {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*n))
    (bound:‖D.B‖≤3/2): (∀ i,‖z i‖≤2) ∧ ∀ i j,z i≠D.eigenvals j:=by
  classical
  refine ⟨?_,NLARootOldPoleMatchedSource.matched_queries_away D z near⟩
  intro i
  have large:=D.H_large
  have pos:0<D.H:=by linarith
  have half:D.H⁻¹≤1/2:=by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ pos (by norm_num : (0:ℝ)<2)).mpr
    linarith
  have cap:D.H⁻¹^(60*n)≤D.H⁻¹^1:=pow_le_pow_of_le_one (inv_pos.mpr pos).le (by linarith) (by have d:=D.dimension;omega)
  rw [pow_one] at cap
  have root:D.B.charpoly.IsRoot (D.μ i):=by
    change D.B.charpoly.eval (D.μ i)=0;rw [D.factor,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have mu:‖D.μ i‖≤3/2:=(charpoly_root_norm_le_matrix_norm D.B _ root).trans bound
  have sum:=norm_add_le (z i-D.μ i) (D.μ i)
  rw [sub_add_cancel] at sum
  linarith only [near i,cap,half,mu,sum]
end NLARootBatch.Packed
end
