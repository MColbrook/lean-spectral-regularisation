module

public import SpectralRegularisation.Implementation.RootBatchTransportGroupReadSpansWork
public import SpectralRegularisation.Implementation.RootBatchFrozenTargetOutputWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
theorem GroupEntryPrefix.at_group {a f : MachineState} {B : ℕ} (h : GroupEntryPrefix a f B) (j : ℕ) :
    GroupEntryPrefix a (groupAt f j) B :=by
  refine ⟨h.words,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | simpa [groupAt] using h.directory
    | simpa [groupAt] using h.scratch
    | simpa [groupAt] using h.width
    | simpa [groupAt] using h.ordinal
    | simpa [groupAt] using h.sum
    | simpa [groupAt] using h.node
    | intro side;have ne : selectedPanel side≠133000:=by cases side <;> decide
      simpa [groupAt,Function.update_of_ne ne] using h.panel side

theorem GroupEntryPrefix.scene {a f : MachineState} {B : ℕ} (h : GroupEntryPrefix a f B) (j : ℕ) (q : ℕ→ℕ)
    (bound : a.indices 133001+21*j+21≤B) :
    GroupWordFrame (storedScene (groupAt a j) q) (storedScene (groupAt f j) q) B :=
  frozen_group_from_prefix q (h.at_group j) (by simp [groupAt]) bound

theorem GroupEntryPrefix.directory_words {a f : MachineState} {B : ℕ} (h : GroupEntryPrefix a f B) (j : ℕ)
    (q : ℕ→ℕ) (bound : a.indices 133001+21*j+21≤B)
    (words : ∀ x∈groupNaturalFields,a.memory (a.indices 133001+21*j+x.1)=(q x.1:ℝ)) :
    ∀ x∈groupNaturalFields,f.memory (f.indices 133001+21*j+x.1)=(q x.1:ℝ):=by
  intro x hx
  have low : ∀ y∈groupNaturalFields,y.1<21:=by decide +kernel
  have small:=low x hx
  rw [h.directory,h.words _ (by omega)];exact words x hx

theorem FrozenTargetGroups.from_prefix {a f : MachineState} {N count B : ℕ} {side : Bool} {gs : ℕ→SelectedGroup} {q : ℕ→ℕ→ℕ}
    (old : FrozenTargetGroups a N count side gs q) (h : GroupEntryPrefix a f B)
    (bound : B≤a.indices 132797) (below : ∀ j<count,a.indices 133001+21*j+21≤B)
    (read : ∀ j<count,GroupReadBounds (gs j) (storedScene (groupAt a j) (q j)) side B) :
    FrozenTargetGroups f N count side gs q:=by
  refine ⟨?_,?_,old.height,?_,?_,?_⟩
  · rw [h.sum,h.scratch];exact old.room
  · intro j hj;rw [h.directory,h.sum];exact old.directorySpan j hj
  · intro j hj;exact h.directory_words j (q j) (below j hj) (old.natural j hj)
  · intro j hj;exact (h.scene j (q j) (below j hj)).inputs (read j hj) (old.data j hj)
  · intro j hj;rw [h.sum];exact ((h.scene j (q j) (below j hj)).read_bounds (read j hj)).enlarge bound
end NLARootBatch.Packed
end
