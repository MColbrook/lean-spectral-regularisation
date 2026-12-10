module

public import SpectralRegularisation.Implementation.RootBatchGramRowEstimatesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Cauchy--Schwarz from mathlib gives a dimension-independent bound on
the Gram entries of the actual R columns. No matrix product is assumed
to have been supplied in memory by this analytic lemma. -/
theorem gram_column_bound {n m : ℕ} (R : Matrix (Fin n) (Fin m) ℂ)
    (columns : ∀ j, ‖(WithLp.toLp 2 (fun k => R k j) : EuclideanSpace ℂ (Fin n))‖≤4)
    (i j : Fin m) : ‖∑ k, star (R k i)*R k j‖≤16 := by
  let u : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun k => R k i)
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun k => R k j)
  have identify : (∑ k, star (R k i)*R k j)=inner ℂ u v := by
    change (∑ k, star (R k i)*R k j) = ∑ k, R k j*star (R k i)
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  rw [identify]
  calc
    _ ≤ ‖u‖*‖v‖ := norm_inner_le_norm u v
    _ ≤ 4*4 := mul_le_mul (columns i) (columns j) (norm_nonneg _) (by norm_num)
    _ = 16 := by norm_num

end NLARootBatch.MomentConstruction
end
