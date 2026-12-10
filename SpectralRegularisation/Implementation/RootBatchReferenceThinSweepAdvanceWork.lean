module

public import SpectralRegularisation.Implementation.RootBatchReferenceThinSweepInvariantWork
public import SpectralRegularisation.Implementation.RootBatchReferenceConstructThinGroupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLARootBatch.GroupDriver

theorem construct_thin_permanent_ports (left : Bool) {s f : MachineState} {t : ℕ}
    (ex : execute (constructThinGroup left) t s=some f) :
    (∀ k∈permanentSourcePorts,f.indices k=s.indices k) ∧ f.indices 183048=s.indices 183048 ∧ f.indices 183049=s.indices 183049 := by
  have code : ∀ k∈permanentSourcePorts,programKeepsIndex (constructThinGroup left) k:=by
    cases left <;> unfold programKeepsIndex <;> decide +kernel
  refine ⟨fun k hk=>execute_keeps_index _ _ _ _ _ (code k hk) ex,thin_pass_one_preserved left ex,?_⟩
  apply execute_keeps_index _ _ _ _ _ _ ex;cases left <;> unfold programKeepsIndex <;> decide +kernel

theorem advance_thin_invariant {n r l F G original active floor j : ℕ} {left : Bool}
    {D : SourceData n r l} {levels : Fin n→ℕ} {anchor : ℕ→ℝ} {s out : MachineState}
    (g : Fin (groupCount (orderedLevel levels))) (idx : g.val=j)
    (h : ThinSweepState left D levels F G original active floor j anchor s)
    (FV : F≤active) (GV : G≤active) (dir : original+5*groupCount (orderedLevel levels)≤active)
    (arena : active+21*groupCount (orderedLevel levels)≤floor)
    (move : s.indices 31≤out.indices 31) (keep : ∀ k∈permanentSourcePorts,out.indices k=s.indices k)
    (fword : out.indices 183049=s.indices 183049)
    (current : ArchivedThin left D levels (active+21*g.val) (runStart (orderedLevel levels) g)
      (groupSize (orderedLevel levels) g) (2^groupLevel (orderedLevel levels) g) floor (out.indices 31) out.memory)
    (safe : ∀ x,x<s.indices 31 → (∀ i,isThinOffset i → x≠active+21*g.val+i) → out.memory x=s.memory x) :
    ThinSweepState left D levels F G original active floor (j+1) anchor out := by
  have area : active≤floor:=by omega
  have before (x : ℕ) (hx : x<active) : out.memory x=s.memory x:=by
    apply safe x (hx.trans_le (area.trans h.live));intro i _;omega
  have next : floor≤out.indices 31:=h.live.trans move
  have view:SourceView n levels D.X₀ D.W₀ D.eigenvals F out:=by
    apply h.view.transport (g:=out) (FV.trans (area.trans next)) (fun x hx=>before x (hx.trans_le FV))
    intro k hk;simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> exact keep _ (by decide)
  have raw:NumeratorInputs D G out:=by
    apply h.numerators.transport (g:=out) (fun x hx=>before x (hx.trans_le GV))
    intro k hk;simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> exact keep _ (by decide)
  refine ⟨(keep _ (by decide)).trans h.dim,(keep _ (by decide)).trans h.table,
    (keep _ (by cases left <;> decide)).trans h.side,fword.trans h.floor_word,next,view,raw,?_,?_,?_,?_⟩
  · intro k;obtain ⟨a,b,c,d,e⟩:=h.directory k;have kbound:=k.isLt
    exact ⟨(before _ (by omega)).trans a,(before _ (by omega)).trans b,(before _ (by omega)).trans c,
      (before _ (by omega)).trans d,(before _ (by omega)).trans e⟩
  · intro x hx;exact (before x hx).trans (h.old x hx)
  · intro x hx other;exact (safe x (hx.trans_le h.live) (other g)).trans (h.untouched x hx other)
  · intro k lim
    by_cases eq : k=g
    · subst k;exact current
    · have distinct : k.val≠g.val:=fun e=>eq (Fin.ext e)
      have pri : k.val<j:=by omega
      apply (h.previous k pri).transport move
      · intro i hi
        have cap:=thin_offset_lt hi
        have kb:=k.isLt
        apply safe _ (by have:=h.live;omega)
        intro r hr;have rc:=thin_offset_lt hr;omega
      · intro x low within
        apply safe x within
        intro i hi;have r:=thin_offset_lt hi;have gb:=g.isLt;omega
end NLARootBatch.ReferenceTransport
end
