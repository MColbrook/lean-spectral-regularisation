module

public import SpectralRegularisation.Implementation.RootBatchAllTargetGroupsWork
public import SpectralRegularisation.Implementation.RootBatchFrozenGroupSceneWork
public import SpectralRegularisation.Implementation.RootBatchGroupReadTransportWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient

def frozenValues (a : MachineState) (left : Bool) (groups : ℕ→SelectedGroup) (q : ℕ→ℕ→ℕ) (j i : ℕ) : ℂ :=
  if i<(groups j).height then (groups j).value (storedScene (groupAt a j) (q j)) left i else 0

/-- Each condition is a fact about the entry state alone. In particular,
the directory and all read-only matrices precede the accumulator. -/
structure FrozenTargetGroups (a : MachineState) (N count : ℕ) (left : Bool) (groups : ℕ→SelectedGroup) (q : ℕ→ℕ→ℕ) : Prop where
  room : a.indices 132797+2*N≤a.indices 133011
  directorySpan : ∀ j<count,a.indices 133001+21*j+21≤a.indices 132797
  height : ∀ j<count,(groups j).height≤N
  natural : ∀ j<count,∀ x∈groupNaturalFields,a.memory (a.indices 133001+21*j+x.1)=(q j x.1:ℝ)
  data : ∀ j<count,(groups j).Inputs (storedScene (groupAt a j) (q j)) N left
  bounds : ∀ j<count,GroupReadBounds (groups j) (storedScene (groupAt a j) (q j)) left (a.indices 132797)

theorem FrozenTargetGroups.stored {a : MachineState} {N count : ℕ} {left : Bool} {groups : ℕ→SelectedGroup} {q : ℕ→ℕ→ℕ}
    (h : FrozenTargetGroups a N count left groups q) :
    StoredTargetGroups a N count left groups q (frozenValues a left groups q) :=by
  refine ⟨h.room,h.height,?_,?_,?_,?_⟩
  · intro s j hj idx fr x hx
    have dw : s.indices 133001=a.indices 133001:=fr.large _ (by decide) (by decide) (by decide)
    have small : ∀ v∈groupNaturalFields,v.1<15:=by decide +kernel
    have lo:=small x hx
    have sp:=h.directorySpan j hj
    have top:=h.room
    rw [dw,fr.words _ (by omega) (Or.inl (by omega))];exact h.natural j hj x hx
  · intro s j hj idx fr
    exact (frozen_group_scene (q j) fr idx h.room (h.directorySpan j hj)).inputs (h.bounds j hj) (h.data j hj)
  · intro s j hj idx fr i hi
    rw [frozenValues,if_pos hi];unfold SelectedGroup.value
    have tr:=frozen_group_scene (q j) fr idx h.room (h.directorySpan j hj)
    congr 1;unfold referenceDot;apply Finset.sum_congr rfl;intro k hk
    change groupEntry (groups j).triangle i k*(originalTerm (storedScene s (q j)) left k/_) =
      groupEntry (groups j).triangle i k*(originalTerm (storedScene (groupAt a j) (q j)) left k/_)
    rw [tr.original (h.bounds j hj) k (Finset.mem_range.mp hk)]
  · intro j _ i hzero;simp [frozenValues,show ¬ i < (groups j).height by omega]

theorem frozen_target_from_directory (a : MachineState) (pc : a.pc=0) (N count : ℕ) (left : Bool)
    (groups : ℕ→SelectedGroup) (q : ℕ→ℕ→ℕ) (book : FrozenTargetGroups a N count left groups q)
    (zero : a.indices 133000=0) (num : a.indices 133002=count) (one : a.indices 133003=1) :
    ∃ t f,execute (targetGroupScan left) t a=some f ∧ Halted (targetGroupScan left) f ∧
      t≤groupClockPrefix groups q (a.indices 143000) count+1 ∧
      (∀ i<N,‖complexWord f.memory (a.indices 132797+2*i)-
        (complexWord a.memory (a.indices 132797+2*i)+blockPrefix (frozenValues a left groups q) count i)‖
        ≤(count:ℝ)*(1/(100000*(N:ℝ)^10))) ∧ GroupLoopFrame a f N ∧ f.indices 133000=count :=
  all_target_groups a pc N count left groups q _ book.stored zero num one
end NLARootBatch.Packed
end
