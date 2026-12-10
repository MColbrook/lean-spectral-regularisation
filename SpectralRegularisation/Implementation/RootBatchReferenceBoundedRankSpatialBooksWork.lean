module

public import SpectralRegularisation.Implementation.RootBatchRankSourceAndDirectoryGuardWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSpatialBooksAcrossRefreshWork
public import SpectralRegularisation.Implementation.RootBatchReferenceReopenForMeasuredSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace NLARootBatch.MomentGeometry
open NLARootMixedQR NLARootBatch.TriangularPreparation NLANaturalIndexCode
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.LocalTarget NLARootBatch.ExactHead
  NLARootBatch.PrecisionGroups NLARootBatch.Packed NLAResolventTrueVectors NLARootGeneralCandidate
  NLARootBatch.ReferenceTransport NLARootBatch.FinalQ NLARootBatch.ReferenceStarter

theorem bounded_rank_spatial_books {n d prec τ stageStart stageEnd F G:ℕ}{r l r' l':ℕ}
    (D:SourceData n r l)(E:SourceData n r' l')(lv:Fin n→ℕ)(floors:Bool→ℕ)(R:Bool→CMatrix n)
    (z:Fin n→ℂ)(pick:Selected E z){a f:MachineState}
    (same:E.eigenvals=D.eigenvals)(head:HeadMemory E z pick lv R d F G f)
    (words:SpatialBankWords n d τ prec a)
    (resident:∀side,ResidentSpatialSide side (sortedLowPole D lv side d) prec (τ+14) (floors side)
        (a.indices (gramDirectoryPort side)) (extendR (R side)) a)
    (banks:∀side,IntegerGramBank n d prec (extendR (R side)) (a.indices (mantissaPort side)) a)
    (stage:stageEnd≤a.indices 183049)
    (dir:∀side,a.indices 183049≤a.indices (gramDirectoryPort side))
    (pool:∀side,a.indices 183049≤floors side)
    (digits:∀side,a.indices 183049≤a.indices (mantissaPort side))
    (growth:a.indices 31≤f.indices 31)
    (frame:∀i:ℕ,Nat.lt i (a.indices 31) → (Nat.lt i stageStart ∨ Nat.le stageEnd i) →
        (Nat.lt i (a.indices 183040) ∨ Nat.le (a.indices 183049) i) → f.memory i=a.memory i)
    (guard:∀i∈sourceAndDirectoryPorts,f.indices i=a.indices i ∧ f.registers i=a.registers i):
    SpatialBankWords n d τ prec f ∧
    (∀side,ResidentSpatialSide side (sortedLowPole E lv side d) prec (τ+14) (floors side)
        (f.indices (gramDirectoryPort side)) (extendR (R side)) f ∧
      IntegerGramBank n d prec (extendR (R side)) (f.indices (mantissaPort side)) f):=by
  constructor
  · exact ⟨head.dim,head.cut,((guard _ (by decide)).1).trans words.requested,
      ((guard _ (by decide)).1).trans words.threshold,((guard _ (by decide)).1).trans words.depth,
      ((guard _ (by decide)).1).trans words.terms,((guard _ (by decide)).1).trans words.width,
      ((guard _ (by decide)).1).trans words.bits,((guard _ (by decide)).2).trans words.mesh,
      ((guard _ (by decide)).2).trans words.shift,((guard _ (by decide)).2).trans words.radix⟩
  · intro side
    apply spatial_books_across_refresh D E lv side (extendR (R side)) same (resident side) (banks side)
        le_rfl stage (dir side) (pool side) (digits side) growth frame
    · exact (guard _ (by cases side <;> decide)).1
    · exact (guard _ (by cases side <;> decide)).1
    · intro u v key
      apply (guard _ ?_).1
      simp only [sourceControlPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at key
      rcases key with h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩:=h <;> cases side <;> decide
end NLARootBatch.MomentGeometry
end
