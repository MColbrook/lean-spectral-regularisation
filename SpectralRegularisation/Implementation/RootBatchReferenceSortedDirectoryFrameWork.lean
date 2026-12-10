module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedDirectoryEntryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

theorem SourceView.enlarge {n F G : ℕ} {levels : Fin n→ℕ} {X W : CMatrix n}
    {poles : Fin n → ℂ} {s : MachineState} (v : SourceView n levels X W poles F s)
    (more : F≤G) (fits : G≤s.indices 31) : SourceView n levels X W poles G s :=
  ⟨fits,v.table.trans more,v.norms.trans more,v.right.trans more,v.left.trans more,
    v.nodes.trans more,v.rows,v.physical_right,v.physical_left,v.physical_poles,v.squares⟩

/-- A consumer may write above the reserved five-word directory. It retains
every original run descriptor with no assumptions about its newer memory. -/
theorem directory_rows_after_prefix {n base F : ℕ} {level : Fin n→ℕ} {old : ℕ→ℝ}
    {s g : MachineState} (dir : DirectoryComplete level base (base+5*n) old s)
    (inside : base+5*n≤F) (before : ∀ x, x<F → g.memory x=s.memory x) :
    ∀ j, StoredRun level base j g.memory := by
  intro j
  have count := count_le_dimension level
  have cap : j.val<n := j.isLt.trans_le count
  obtain ⟨start,size,bits,height,key⟩ := dir.rows j
  refine ⟨(before _ (by omega)).trans start,(before _ (by omega)).trans size,
    (before _ (by omega)).trans bits,(before _ (by omega)).trans height,
    (before _ (by omega)).trans key⟩

theorem source_and_directory_after_prefix {n base F : ℕ} {levels : Fin n→ℕ}
    {X W : CMatrix n} {poles : Fin n→ℂ} {old : ℕ→ℝ} {s g : MachineState}
    (view : SourceView n levels X W poles base s)
    (dir : DirectoryComplete (orderedLevel levels) base (base+5*n) old s)
    (bound : base+5*n≤F) (fits : F≤g.indices 31)
    (before : ∀ x, x<F → g.memory x=s.memory x)
    (ports : ∀ k, k ∈ [114003,114352,120002,120003,120004] → g.indices k=s.indices k) :
    SourceView n levels X W poles F g ∧ ∀ j, StoredRun (orderedLevel levels) base j g.memory := by
  have grow : base≤F := by omega
  have gview := view.transport (grow.trans fits) (fun a ha => before a (ha.trans_le grow)) ports
  exact ⟨gview.enlarge grow fits,directory_rows_after_prefix dir bound before⟩
end NLARootBatch.ReferenceTransport
end
