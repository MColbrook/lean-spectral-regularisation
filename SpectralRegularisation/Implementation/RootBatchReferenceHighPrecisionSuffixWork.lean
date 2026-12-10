module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedDirectoryFiveFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open NLARootBatch.OccupiedGroups NLARootBatch.PrecisionGroups
open scoped BigOperators

def highCount {n:ℕ} (level:Fin n→ℕ) (τ:ℕ):ℕ:=(Finset.univ.filter (fun i:Fin n=>τ<2^(level i))).card
def highGroupSize {n:ℕ} (level:Fin n→ℕ) (τ:ℕ) (g:Fin (groupCount level)):ℕ:=
  if τ<2^(groupLevel level g) then groupSize level g else 0

theorem high_group_count {n:ℕ} (level:Fin n→ℕ) (τ:ℕ):
    (∑ g:Fin (groupCount level),highGroupSize level τ g)=highCount level τ:=by
  classical
  have reindex: (∑ v:(Σ g:Fin (groupCount level),Fin (groupSize level g)),
      if τ<2^(level (labels level v)) then 1 else 0)=∑ i:Fin n,if τ<2^(level i) then 1 else 0:=
    (labels level).sum_comp (fun i:Fin n=>if τ<2^(level i) then (1:ℕ) else 0)
  rw [Fintype.sum_sigma] at reindex
  simp_rw [labels_level] at reindex
  calc
    _=∑ g:Fin (groupCount level),∑ _k:Fin (groupSize level g),if τ<2^(groupLevel level g) then 1 else 0:=by
      apply Finset.sum_congr rfl;intro g _
      by_cases h:τ<2^(groupLevel level g) <;> simp [highGroupSize,h]
    _=∑ i:Fin n,if τ<2^(level i) then 1 else 0:=reindex
    _=_:=by simp only [highCount,Finset.sum_boole,Nat.cast_id]

theorem high_labels_are_prefix {n:ℕ} (level:Fin n→ℕ) (τ:ℕ) (desc:Antitone level) (i:Fin n):
    i.val<highCount level τ ↔ τ<2^(level i):=by
  let b:Fin n→ℕ:=fun k=>2^(level k)
  have down:Antitone b:=fun i j h=>Nat.pow_le_pow_right (by decide : 0<2) (desc h)
  have th:=threshold_iff_before_height b down (τ+1) i
  have eq:(Finset.univ.filter (fun k:Fin n=>τ+1≤b k)).card=highCount level τ:=by
    unfold highCount
    rfl
  rw [eq] at th
  exact th.symm

theorem high_bit_mass {n:ℕ} (level:Fin n→ℕ) (τ:ℕ):
    highCount level τ*τ≤∑ i:Fin n,2^(level i):=by
  classical
  let S:=Finset.univ.filter (fun i:Fin n=>τ<2^(level i))
  calc
    _=∑ _k∈S,τ:=by simp [highCount,S]
    _≤∑ k∈S,2^(level k):=by
      apply Finset.sum_le_sum;intro i hi;exact (Finset.mem_filter.mp hi).2.le
    _≤_:=Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem high_count_le {n:ℕ} (level:Fin n→ℕ) (τ:ℕ):highCount level τ≤n:=by
  unfold highCount
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
end NLARootBatch.MomentGeometry
end
