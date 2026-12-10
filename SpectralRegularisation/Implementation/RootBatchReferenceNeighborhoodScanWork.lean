module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellGridWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open scoped BigOperators

/-- Candidate coarse/fine pairs are indexed by coarse neighborhoods.
At each finer or equal level and each pair of feature types, each source
in the neighborhood is visited once to accumulate the entry for its key. -/
def pairScanLength {d:ℕ} (key:ℕ→Fin d→GridKey) (T r s:ℕ):ℕ:=
  ∑ h∈Finset.range (T+1),∑ _k∈Finset.Icc h T,
    ∑ I∈occupied (key h),(neighborhoodSources 40 (key h) I).card*((r+1)*(s+1))^2

theorem pair_scan_length {d:ℕ} (key:ℕ→Fin d→GridKey) (T r s:ℕ):
    pairScanLength key T r s≤6561*d*(r+1)^2*(s+1)^2*(T+1)^2:=by
  let A:=((r+1)*(s+1))^2
  have work(h:ℕ):(∑ I∈occupied (key h),(neighborhoodSources 40 (key h) I).card*A)≤d*6561*A:=by
    rw [←Finset.sum_mul]
    exact Nat.mul_le_mul_right A (total_neighborhood_lengths 40 (key h))
  have level(h:ℕ):(∑ _k∈Finset.Icc h T,∑ I∈occupied (key h),(neighborhoodSources 40 (key h) I).card*A)≤(T+1)*(d*6561*A):=by
    have bound: (Finset.Icc h T).card≤T+1:=by rw [Nat.card_Icc];omega
    simpa only [Finset.sum_const,smul_eq_mul] using Nat.mul_le_mul bound (work h)
  unfold pairScanLength
  calc
    _≤∑ _h∈Finset.range (T+1),(T+1)*(d*6561*A):=by apply Finset.sum_le_sum;intro h _;exact level h
    _=_:=by simp [A];ring

/-- Number of rounded Gram entries in all neighborhoods when each
cell I retains only columns occupied by that cell and rows in N(I). -/
theorem retained_gram_entries_per_level {d:ℕ} (key:Fin d→GridKey):
    (∑ I∈occupied key,(neighborhoodSources 40 key I).card*(Finset.univ.filter (fun i=>key i=I)).card)≤d*d:=by
  classical
  have cap(I:GridKey):(neighborhoodSources 40 key I).card≤d:=by
    simpa using Finset.card_le_card (Finset.subset_univ (neighborhoodSources 40 key I))
  have partition:(∑ I∈occupied key,(Finset.univ.filter (fun i=>key i=I)).card)=d:=by
    calc
      _=∑ I∈occupied key,∑ i:Fin d,if key i=I then 1 else 0:=by
        apply Finset.sum_congr rfl;intro I _;simp [Finset.sum_boole]
      _=∑ i:Fin d,∑ I∈occupied key,if key i=I then 1 else 0:=Finset.sum_comm
      _=_:=by
        have belongs(i:Fin d):key i∈occupied key:=Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
        simp [belongs]
  calc
    _≤∑ I∈occupied key,d*(Finset.univ.filter (fun i=>key i=I)).card:=by
      apply Finset.sum_le_sum;intro I _;exact Nat.mul_le_mul_right _ (cap I)
    _=_:=by rw [←Finset.mul_sum,partition]
end NLARootBatch.MomentGeometry
end
