module

public import SpectralRegularisation.Implementation.RootBatchTriangularPartitionWork
public import SpectralRegularisation.Implementation.RootBatchContiguousPrecisionGroupsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

theorem partition_actual_runs {n : ℕ} (lev : Fin n→ℕ) (ord : Antitone lev) (a : MachineState)
    (left : Bool) (gs : ℕ→SelectedGroup) (fields : ℕ→ℕ→ℕ) (R : Matrix (Fin n) (Fin n) ℂ) (y : Fin n→ℂ)
    (size : ∀ g : Fin (groupCount lev),(gs g.val).size=groupSize lev g)
    (high : ∀ g : Fin (groupCount lev),(gs g.val).height=height lev g)
    (upper : ∀ i j : Fin n,j.val < i.val → R i j=0)
    (table : ∀ g : Fin (groupCount lev),∀ i : Fin n,i.val<height lev g → ∀ j : Fin (groupSize lev g),
      4*groupEntry (gs g.val).triangle i.val j.val=R i (column lev g j))
    (values : ∀ g : Fin (groupCount lev),∀ j : Fin (groupSize lev g),
      originalTerm (storedScene (groupAt a g.val) (fields g.val)) left j.val/((gs g.val).target-(gs g.val).poles j.val)=y (column lev g j)) :
    Nonempty (GroupPartition a left n (groupCount lev) gs fields R y) :=by
  let castRuns : (Σ g : Fin (groupCount lev),Fin (gs g.val).size) ≃ (Σ g : Fin (groupCount lev),Fin (groupSize lev g)):=
    Equiv.sigmaCongrRight (fun g=>finCongr (size g))
  let perm : (Σ g : Fin (groupCount lev),Fin (groupSize lev g)) ≃ Fin n:=
    contiguousLabels lev ord
  refine ⟨⟨castRuns.trans perm,?_,upper,?_,?_⟩⟩
  · intro g j;change runStart lev g+j.val<(gs g.val).height
    rw [high,height_run_start_size]
    exact Nat.add_lt_add_left (j.isLt.trans_eq (size g)) _
  · intro g i hi j;exact table g i (hi.trans_eq (high g)) (finCongr (size g) j)
  · intro g j;exact values g (finCongr (size g) j)
end NLARootBatch.ReferenceTransport
end
