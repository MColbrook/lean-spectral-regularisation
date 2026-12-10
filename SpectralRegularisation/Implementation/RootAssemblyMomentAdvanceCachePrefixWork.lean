module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialCacheInvariantWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.Packed

theorem advance_cache_prefix {n d p floor levels h j:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a s f:MachineState}
    (now:SpatialCachePrefix p floor levels side x R a h j s)(hl:h<levels)(jl:j<n-d)
    (endFits:slotEnd (a.indices (gramDirectoryPort side)) levels (n-d)≤floor)
    (record:ℕ)(address:record=descriptorAddress (a.indices (gramDirectoryPort side)) (n-d) h j)
    (kept:∀z,z<s.indices 31 → z<record ∨ record+12≤z → f.memory z=s.memory z)
    (placed:FirstCellRank x h ⟨j,jl⟩ → Nonempty (PublishedWindow p floor record (f.indices 31) x h ⟨j,jl⟩ R f.memory))
    (larger:s.indices 31≤f.indices 31)(rank:f.indices 190521=j+1)
    (ix:∀i∈sweepInts,f.indices i=s.indices i)(re:∀i∈sweepReals,f.registers i=s.registers i):
    SpatialCachePrefix p floor levels side x R a h (j+1) f:=by
  let dir:=a.indices (gramDirectoryPort side)
  have start:dir≤record:=address.symm ▸ slot_starts
  have bound:record+12≤slotEnd dir levels (n-d):=address.symm ▸ slot_fits hl jl
  have done:record+12≤floor:=bound.trans endFits
  refine ⟨(ix _ (by decide)).trans now.level,rank,(ix _ (by decide)).trans now.dimension,
    (ix _ (by decide)).trans now.total,(re _ (by decide)).trans now.power,?_,?_,now.grown.trans larger,?_,?_⟩
  · intro i hi ne;exact (ix i hi).trans (now.idx i hi ne)
  · intro i hi ne;exact (re i hi).trans (now.reg i hi ne)
  · intro z lo outside;apply (kept _ (lo.trans_le now.grown) _).trans (now.preExisting z lo outside)
    exact outside.imp (fun e=>e.trans_le start) (fun e=>bound.trans e)
  · intro g r previous first
    by_cases atNew:g=h ∧ r.val=j
    · obtain ⟨rfl,rj⟩:=atNew
      have eq:r=⟨j,jl⟩:=Fin.ext rj
      subst r;rw [←address];exact placed first
    · have earlier:g<h ∨ g=h ∧ r.val<j:=by
        rcases previous with u|⟨eq,lt⟩
        · exact Or.inl u
        · exact Or.inr ⟨eq,by by_contra! bad;exact atNew ⟨eq,by omega⟩⟩
      obtain ⟨w⟩:=now.known _ _ earlier first
      have apart:descriptorAddress dir (n-d) g r.val+12≤record:=by
        rw [address];exact descriptor_slots_separate r.isLt jl earlier
      apply w.transport larger
      · intro q ql
        have cap:=w.packed.record
        have reach:floor≤s.indices 31:=by
          have low:=w.invLow;have up:=w.invEnd;omega
        exact kept _ (by dsimp [dir] at apart;omega) (Or.inl (by dsimp [dir] at apart;omega))
      · intro y low high;exact kept y high (Or.inr (done.trans low))
end NLARootBatch.MomentConstruction
end
