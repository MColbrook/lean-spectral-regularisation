module

public import SpectralRegularisation.Implementation.RootBatchReferenceBothRInputPortsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceBothObservedThinSweepsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.TriangularPreparation
open NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

/-- The full incoming original source survives both R writes, before the
two thin sweeps run. Both orientation arenas begin after the source. -/
theorem paired_r_keeps_thin_inputs {n r l F G : ℕ} {D : SourceData n r l} {levels : Fin n→ℕ}
    {a f : MachineState} {t : ℕ}
    (ex : execute bothOccupiedR t a=some f) (grow : a.indices 31≤f.indices 31)
    (source : SourceView n levels D.X₀ D.W₀ D.eigenvals F a) (numer : NumeratorInputs D G a)
    (flow : F≤a.indices 183040) (glow : G≤a.indices 183040) (active : a.indices 183040≤a.indices 183041)
    (record : a.indices 180013+5*groupCount (orderedLevel levels)≤a.indices 183040)
    (live : a.indices 183040≤a.indices 31) (rows : ∀ g,StoredRun (orderedLevel levels) (a.indices 180013) g a.memory)
    (frame : ∀ x,x<a.indices 31 → (∀ side:Bool,x<a.indices (descriptorArenaPort side) ∨
      a.indices (descriptorArenaPort side)+21*groupCount (orderedLevel levels)≤x) → f.memory x=a.memory x) :
    ∀ s : MachineState,s.memory=f.memory → s.indices=f.indices →
      SourceView n levels D.X₀ D.W₀ D.eigenvals F s ∧ NumeratorInputs D G s ∧
      (∀ g,StoredRun (orderedLevel levels) (s.indices 180013) g s.memory) ∧
      ∀ k∈staticSweepPorts,s.indices k=a.indices k := by
  intro s mem ix
  have fixed (k : ℕ) (h : k∈staticSweepPorts) : s.indices k=a.indices k:=(congrFun ix k).trans (both_r_preserves_source_ports ex k h)
  have old (x : ℕ) (hx : x<a.indices 183040) : s.memory x=a.memory x:=by
    apply (congrFun mem x).trans (frame x (hx.trans_le live) ?_)
    intro side;apply Or.inl;cases side
    · exact hx
    · exact hx.trans_le active
  have view : SourceView n levels D.X₀ D.W₀ D.eigenvals F s:=by
    apply source.transport (g:=s) (by rw [ix];exact source.live.trans grow) (fun x hx=>old x (hx.trans_le flow))
    intro k hk;apply fixed
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> decide
  have inputs : NumeratorInputs D G s:=by
    apply numer.transport (g:=s) (fun x hx=>old x (hx.trans_le glow))
    intro k hk;apply fixed
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> decide
  refine ⟨view,inputs,?_,fixed⟩
  intro g;rw [fixed 180013 (by decide)]
  obtain ⟨a0,a1,a2,a3,a4⟩:=rows g
  have lim:=g.isLt
  exact ⟨(old _ (by omega)).trans a0,(old _ (by omega)).trans a1,(old _ (by omega)).trans a2,
    (old _ (by omega)).trans a3,(old _ (by omega)).trans a4⟩
end NLARootBatch.ReferenceTransport
end
