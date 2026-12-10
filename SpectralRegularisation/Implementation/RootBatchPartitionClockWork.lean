module

public import SpectralRegularisation.Implementation.RootBatchTriangularPartitionWork
public import SpectralRegularisation.Implementation.RootBatchScheduledClockWork
public import SpectralRegularisation.Implementation.RootBatchDyadicTriangularWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

theorem GroupPartition.count_of_occupied {a : MachineState} {left : Bool} {N count : ℕ} {gs : ℕ→SelectedGroup}
    {q : ℕ→ℕ→ℕ} {R : Matrix (Fin N) (Fin N) ℂ} {y : Fin N→ℂ} (p : GroupPartition a left N count gs q R y)
    (used : ∀ g : Fin count,1≤(gs g.val).size) : count≤N :=by
  classical
  have card :=Fintype.card_congr p.labels
  have parts : ∑ g : Fin count,(gs g.val).size=N:=by simpa only [Fintype.card_sigma,Fintype.card_fin] using card
  calc
    count = ∑ _ : Fin count,1:=by simp
    _ ≤ ∑ g : Fin count,(gs g.val).size:=Finset.sum_le_sum (fun i _=>used i)
    _ = _:=parts

theorem GroupPartition.precision_total {a : MachineState} {left : Bool} {N count : ℕ} {gs : ℕ→SelectedGroup}
    {q : ℕ→ℕ→ℕ} {R : Matrix (Fin N) (Fin N) ℂ} {y : Fin N→ℂ} (p : GroupPartition a left N count gs q R y)
    (levels : Fin count→ℕ) (original : Fin N→ℕ) (unique : Function.Injective levels)
    (onGroup : ∀ j k,original (p.labels ⟨j,k⟩)=levels j)
    (bits : ∀ j : Fin count,(gs j.val).levelBits=2^(levels j))
    (heights : ∀ j : Fin count,(gs j.val).height=(Finset.univ.filter (fun i=>levels j≤original i)).card) :
    (∑ j : Fin count,((gs j.val).size+(gs j.val).height)*(gs j.val).levelBits)≤3*∑ i : Fin N,2^(original i) :=by
  classical
  have byRows : (∑ j : Fin count,(gs j.val).size*(gs j.val).levelBits)=∑ i : Fin N,2^(original i):=by
    rw [←p.labels.sum_comp (fun i : Fin N=>(2:ℕ)^(original i)),Fintype.sum_sigma]
    apply Finset.sum_congr rfl;intro j _;simp [onGroup,bits]
  have byHeight : (∑ j : Fin count,(gs j.val).height*(gs j.val).levelBits)≤2*∑ i : Fin N,2^(original i):=by
    have raw:=dyadic_triangular_work (Finset.univ.image levels) original
    rw [Finset.sum_image (fun _ _ _ _ eq=>unique eq)] at raw
    simpa only [heights,bits] using raw
  simp only [add_mul,Finset.sum_add_distrib];omega
end NLARootBatch.Packed
end
