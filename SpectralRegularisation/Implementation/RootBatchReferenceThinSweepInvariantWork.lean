module

public import SpectralRegularisation.Implementation.RootBatchReferenceArchivedThinGroupWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedDirectoryFrameWork
public import SpectralRegularisation.Implementation.RootBatchReferenceThinSweepPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLARootBatch.GroupDriver

/-- Group-invariant names the immutable five-word directory, the active
21-word arena, and the arena end shared with the other orientation. -/
structure ThinSweepState {n r l : ℕ} (left : Bool) (D : SourceData n r l) (levels : Fin n→ℕ)
    (F G original active floor j : ℕ) (anchor : ℕ→ℝ) (s : MachineState) : Prop where
  dim : s.indices 178100=n
  table : s.indices 180013=original
  side : s.indices (descriptorBasePort left)=active
  floor_word : s.indices 183049=floor
  live : floor≤s.indices 31
  view : SourceView n levels D.X₀ D.W₀ D.eigenvals F s
  numerators : NumeratorInputs D G s
  directory : ∀ k,StoredRun (orderedLevel levels) original k s.memory
  old : ∀ x,x<active → s.memory x=anchor x
  untouched : ∀ x,x<floor → (∀ k : Fin (groupCount (orderedLevel levels)),∀ i,isThinOffset i → x≠active+21*k.val+i) → s.memory x=anchor x
  previous : ∀ k : Fin (groupCount (orderedLevel levels)),k.val<j →
    ArchivedThin left D levels (active+21*k.val) (runStart (orderedLevel levels) k) (groupSize (orderedLevel levels) k)
      (2^groupLevel (orderedLevel levels) k) floor (s.indices 31) s.memory

theorem ThinSweepState.after_pc_counter {n r l F G original active floor j : ℕ} {left : Bool}
    {D : SourceData n r l} {levels : Fin n→ℕ} {anchor : ℕ→ℝ} {s f : MachineState}
    (h : ThinSweepState left D levels F G original active floor j anchor s)
    (mem : f.memory=s.memory) (ports : ∀ k,k≠181220 → k≠183048 → f.indices k=s.indices k) :
    ThinSweepState left D levels F G original active floor j anchor f := by
  have top:=ports 31 (by decide) (by decide)
  have view:SourceView n levels D.X₀ D.W₀ D.eigenvals F f:=by
    apply h.view.transport (g:=f) (top ▸ h.view.live) (fun x _=>congrFun mem x)
    intro k hk;simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> exact ports _ (by decide) (by decide)
  have raw:NumeratorInputs D G f:=by
    apply h.numerators.transport (g:=f) (fun x _=>congrFun mem x)
    intro k hk;simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> exact ports _ (by decide) (by decide)
  refine ⟨(ports _ (by decide) (by decide)).trans h.dim,(ports _ (by decide) (by decide)).trans h.table,
    (ports _ (by cases left <;> decide) (by cases left <;> decide)).trans h.side,
    (ports _ (by decide) (by decide)).trans h.floor_word,top ▸ h.live,view,raw,?_,?_,?_,?_⟩
  · intro k;rw [mem];exact h.directory k
  · intro x lo;exact (congrFun mem x).trans (h.old x lo)
  · intro x lo other;exact (congrFun mem x).trans (h.untouched x lo other)
  · intro k hk;rw [mem,top];exact h.previous k hk
end NLARootBatch.ReferenceTransport
end
