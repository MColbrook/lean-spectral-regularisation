module

public import SpectralRegularisation.Implementation.RootBatchReferenceThinActualRecordWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedFactoredNumeratorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.Packed NLAResolventTrueVectors

/-- A group slot can be reopened later using the exact descriptor words
and the exact freshly allocated data interval from its production trace. -/
def ArchivedThin {n r l : ℕ} (left : Bool) (D : SourceData n r l) (levels : Fin n→ℕ)
    (slot start rows b floor front : ℕ) (current : ℕ→ℝ) : Prop :=
  ∃ (matrix poles q : ℕ) (U : ℕ→ℕ→ℂ) (src packed written : MachineState),
    floor≤matrix ∧ written.indices 31≤front ∧
    FactoredNumerator left D levels start rows matrix poles b q U src written ∧
    ThinRecord slot b rows packed written ∧
    (∀ i,isThinOffset i → current (slot+i)=written.memory (slot+i)) ∧
    (∀ x,matrix≤x → x<written.indices 31 → current x=written.memory x)

theorem archive_thin {n r l slot start rows b floor matrix poles q : ℕ} {left : Bool}
    {D : SourceData n r l} {levels : Fin n→ℕ} {U : ℕ→ℕ→ℂ} {src packed written : MachineState}
    (lo : floor≤matrix) (f : FactoredNumerator left D levels start rows matrix poles b q U src written)
    (record : ThinRecord slot b rows packed written) :
    ArchivedThin left D levels slot start rows b floor (written.indices 31) written.memory :=
  ⟨matrix,poles,q,U,src,packed,written,lo,le_rfl,f,record,fun _ _=>rfl,fun _ _ _=>rfl⟩

theorem ArchivedThin.transport {n r l slot start rows b floor front newer : ℕ} {left : Bool}
    {D : SourceData n r l} {levels : Fin n→ℕ} {mem next : ℕ→ℝ}
    (cert : ArchivedThin left D levels slot start rows b floor front mem) (grow : front≤newer)
    (fields : ∀ i,isThinOffset i → next (slot+i)=mem (slot+i))
    (data : ∀ x,floor≤x → x<front → next x=mem x) :
    ArchivedThin left D levels slot start rows b floor newer next := by
  obtain ⟨matrix,poles,q,U,src,packed,written,lo,high,fac,rec,wds,vals⟩:=cert
  exact ⟨matrix,poles,q,U,src,packed,written,lo,high.trans grow,fac,rec,
    fun i hi=>(fields i hi).trans (wds i hi),fun x hx within=>(data x (lo.trans hx) (within.trans_le high)).trans (vals x hx within)⟩

theorem thin_offset_lt {i : ℕ} (h : isThinOffset i) : i<21 := by
  unfold isThinOffset at h;omega
end NLARootBatch.ReferenceTransport
end
