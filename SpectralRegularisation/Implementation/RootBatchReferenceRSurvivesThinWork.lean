module

public import SpectralRegularisation.Implementation.RootBatchReferenceBothObservedThinSweepsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceInstallOccupiedRWork
public import SpectralRegularisation.Implementation.RootBatchRDescriptorOwnedFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLARootBatch.TriangularPreparation

theorem cached_r_after_both_thin {n R L floor top cap : ℕ} (level : Fin n→ℕ) {mem next : ℕ→ℝ}
    (order : R+21*groupCount level≤L) (leftEnd : L+21*groupCount level≤floor) (room : floor≤top) (grow : top≤cap)
    (frame : ∀ x,x<top → (∀ (side : Bool) (g : Fin (groupCount level)) i,isThinOffset i →
      x≠(if side then L else R)+21*g.val+i) → next x=mem x)
    (side : Bool) (M : ℕ→ℕ→ℂ) (g : Fin (groupCount level))
    (h : cachedR level M g floor top (if side then L else R) mem) :
    cachedR level M g floor cap (if side then L else R) next := by
  obtain ⟨c,b,d⟩:=h
  refine ⟨c,b,d.transport_owned grow ?_ ?_⟩
  · intro off member
    have slots : ∀ j∈rNaturalFields.map Prod.fst++rRealFields.map Prod.fst,j<21 ∧ ¬isThinOffset j:=by decide +kernel
    obtain ⟨small,different⟩:=slots off member
    have idx:=g.isLt
    apply frame _ (by cases side <;> simp <;> omega)
    intro other k i hi;have si:=thin_offset_lt hi;have fk:=k.isLt
    have diff : off≠i:=fun eq=>different (eq ▸ hi)
    have same (base : ℕ) : base+21*g.val+off≠base+21*k.val+i:=by
      rcases lt_trichotomy g.val k.val with lt|eq|gt <;> omega
    cases side <;> cases other
    · exact same R
    · change R+21*g.val+off≠L+21*k.val+i;omega
    · change L+21*g.val+off≠R+21*k.val+i;omega
    · exact same L
  · intro x lo inside
    apply frame x inside
    intro other k i hi;have si:=thin_offset_lt hi;have fk:=k.isLt
    cases other <;> simp <;> omega
end NLARootBatch.ReferenceTransport
end
