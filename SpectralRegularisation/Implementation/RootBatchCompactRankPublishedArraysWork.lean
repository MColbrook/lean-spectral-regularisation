module

public import SpectralRegularisation.Implementation.RootBatchRankAllWordsCompactionWork
public import SpectralRegularisation.Implementation.RootBatchCompactRankSourceTransfersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.RankStorage
open Matrix DeterministicSpectralRegularisation NLARootBatch.ExactHead
theorem CompactRecord.transfer {n r l : ℕ}{a b : MachineState}(rec : CompactRecord n r l a b) :
    SourceTransfers n r l a b := by
  have one (p w : ℕ)(h : (p,w)∈compactFields) : Transferred a b p (numericWidth n r l w) :=
    ⟨rec.live _ h,rec.words _ h⟩
  have atNode:=rec.ports 113707 (by decide) (by decide) (by decide) (by decide)
  have nodes : Transferred a b 113707 (2*n) := by
    refine ⟨?_,?_⟩
    · rw [atNode,rec.frontier];omega
    · intro i hi;rw [atNode];apply rec.before;omega
  refine ⟨nodes,one 187170 194061 (by decide),one 187171 194062 (by decide),
    one 187173 194063 (by decide),?_,?_,one 113712 194064 (by decide),one 140017 194061 (by decide),?_⟩
  · have h:=one 187172 194064 (by decide)
    change Transferred a b 187172 (2*(n*l)) at h;simpa only [Nat.mul_comm n l] using h
  · have h:=one 113711 194062 (by decide)
    change Transferred a b 113711 (2*(n*r)) at h;simpa only [Nat.mul_comm n r] using h
  · intro side;cases side
    · exact one 187480 180000 (by decide)
    · exact one 187481 180000 (by decide)
end NLARootBatch.RankStorage
end
