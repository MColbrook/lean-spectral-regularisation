module

public import SpectralRegularisation.Implementation.RootBatchMeasuredTargetAggregationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed

theorem dyadic_prefix_mass (k : ℕ) : (∑ h∈Finset.range (k+1),(2:ℕ)^h)+1=2*2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,pow_succ];omega

theorem subset_dyadic_mass (P : Finset ℕ) (k : ℕ) :
    (∑ h∈P,if h≤k then (2:ℕ)^h else 0)≤2*2^k := by
  rw [←Finset.sum_filter]
  have subset : P.filter (fun x=>x≤k)⊆Finset.range (k+1):=by
    intro x hx;exact Finset.mem_range.mpr (by have hk:=(Finset.mem_filter.mp hx).2;omega)
  have le:=(Finset.sum_le_sum_of_subset_of_nonneg (f:=fun x : ℕ=>(2:ℕ)^x) subset (fun _ _ _=>Nat.zero_le _))
  have eq:=dyadic_prefix_mass k;omega

/-- With b_i=2^(level i), the total triangular height charged over all occupied
levels is bounded by twice the sum of the individual bit precisions. -/
theorem dyadic_triangular_work {N : ℕ} (P : Finset ℕ) (level : Fin N→ℕ) :
    (∑ h∈P,(Finset.univ.filter (fun i=>h≤level i)).card*2^h)≤2*(∑ i,2^(level i)) := by
  calc
    _ = ∑ h∈P,∑ i : Fin N,if h≤level i then (2:ℕ)^h else 0 := by
      apply Finset.sum_congr rfl;intro h _
      rw [←Finset.sum_filter];simp
    _ = ∑ i : Fin N,∑ h∈P,if h≤level i then (2:ℕ)^h else 0 := Finset.sum_comm
    _ ≤ ∑ i : Fin N,2*2^(level i):=Finset.sum_le_sum (fun i _=>subset_dyadic_mass P (level i))
    _ = _:=by rw [Finset.mul_sum]
end NLARootBatch.Packed
end
