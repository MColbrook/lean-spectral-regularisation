module

public import SpectralRegularisation.Implementation.RootBatchReferenceGeometryAtNextRankWork
public import SpectralRegularisation.Implementation.RootBatchAcceptedLogFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLARootBatch.Log NLARootBatch.OccupiedGroups NLARootBatch.ReferenceTransport

structure StaticRankMemory {n : ℕ} (levels : Fin n→ℕ)(G finish : ℕ)(s f : MachineState) : Prop where
  before : ∀ i,i < G → f.memory i=s.memory i
  middle : ∀ i,finish ≤ i → i < s.indices 183040 → f.memory i=s.memory i
  after : ∀ i,s.indices 183049 ≤ i → i < s.indices 31 → f.memory i=s.memory i
  descriptors : ∀ i,s.indices 183040 ≤ i → i < s.indices 31 →
    (∀ (side : Bool)(g : Fin (groupCount levels)) j, isThinOffset j →
      i≠(if side then s.indices 183041 else s.indices 183040)+21*g.val+j) → f.memory i=s.memory i

theorem StaticRankMemory.from_rank_query {n G start finish : ℕ}{levels : Fin n→ℕ}{s f : MachineState}
    (s1 : G ≤ start)(s2 : start ≤ finish)(s3 : finish ≤ s.indices 183040)
    (s4 : s.indices 183040 ≤ s.indices 183049)(s5 : s.indices 183049 ≤ s.indices 31)
    (frame : ∀ i,i < s.indices 31 → (i < start ∨ finish ≤ i) → (i < s.indices 183040 ∨ s.indices 183049 ≤ i) → f.memory i=s.memory i)
    (raw : ∀ i,s.indices 183040 ≤ i → i < s.indices 31 →
      (∀ (side : Bool)(g : Fin (groupCount levels)) j, isThinOffset j →
         i≠(if side then s.indices 183041 else s.indices 183040)+21*g.val+j) → f.memory i=s.memory i) :
    StaticRankMemory levels G finish s f := by
  refine ⟨?_,?_,?_,raw⟩
  · intro i hi;exact frame i (by omega) (Or.inl (by omega)) (Or.inl (by omega))
  · intro i lo hi;exact frame i (by omega) (Or.inr lo) (Or.inl hi)
  · intro i lo hi;exact frame i hi (Or.inr (by omega)) (Or.inr lo)

theorem StaticRankMemory.and_prefix {n G finish : ℕ}{levels : Fin n→ℕ}{s a f : MachineState}
    (history : StaticRankMemory levels G finish s a)
    (g : G ≤ s.indices 31)(r : s.indices 183040 ≤ s.indices 31)
    (frame : ∀ i,i < s.indices 31 → f.memory i=a.memory i) : StaticRankMemory levels G finish s f := by
  exact ⟨fun i hi=>(frame i (hi.trans_le g)).trans (history.before i hi),
    fun i lo hi=>(frame i (hi.trans_le r)).trans (history.middle i lo hi),
    fun i lo hi=>(frame i hi).trans (history.after i lo hi),
    fun i lo hi good=>(frame i hi).trans (history.descriptors i lo hi good)⟩

theorem StaticRankMemory.after_accepted_record {n G finish slot : ℕ}{levels : Fin n→ℕ}{s a f : MachineState}
    (history : StaticRankMemory levels G finish s a)
    (slotLow : G ≤ slot)(slotEnd : slot+6*n+2 ≤ finish)(dir : finish ≤ s.indices 183040)
    (arena : s.indices 183040 ≤ s.indices 183049)(allocated : s.indices 183049 ≤ s.indices 31)
    (room : s.indices 31 ≤ a.indices 31)(patch : LogOutside n slot (a.indices 31) a f) :
    StaticRankMemory levels G finish s f := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi;exact (patch i (by omega) (Or.inl (by omega))).trans (history.before i hi)
  · intro i lo hi;exact (patch i (by omega) (Or.inr (by omega))).trans (history.middle i lo hi)
  · intro i lo hi;exact (patch i (hi.trans_le room) (Or.inr (by omega))).trans (history.after i lo hi)
  · intro i lo hi good;exact (patch i (hi.trans_le room) (Or.inr (by omega))).trans (history.descriptors i lo hi good)
end NLARootBatch.ReferenceStarter
end
