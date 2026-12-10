module

public import SpectralRegularisation.Implementation.RootBatchReferenceOppositeSpatialTransportWork
public import SpectralRegularisation.Implementation.RootBatchReferenceReopenedSourceIdentityWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramSpanTransportWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.LocalTarget NLARootBatch.ReferenceTransport
  NLARootBatch.PrecisionGroups NLARootBatch.Packed NLAResolventTrueVectors
theorem spatial_books_across_refresh {n d prec T floor oldB stageStart stageEnd:ℕ}{r l r' l':ℕ}
    (D:SourceData n r l)(E:SourceData n r' l')(lv:Fin n→ℕ)(side:Bool)(R:ℕ→ℕ→ℂ)
    {a f:MachineState}(same:E.eigenvals=D.eigenvals)
    (resident:ResidentSpatialSide side (sortedLowPole D lv side d) prec T floor (a.indices (gramDirectoryPort side)) R a)
    (banks:IntegerGramBank n d prec R (a.indices (mantissaPort side)) a)
    (baseline:a.indices 183049≤oldB)(afterStage:stageEnd≤oldB)(dir:oldB≤a.indices (gramDirectoryPort side))
    (pool:oldB≤floor)(digits:oldB≤a.indices (mantissaPort side))
    (up:a.indices 31≤f.indices 31)
    (old:∀i:ℕ,Nat.lt i (a.indices 31) → (Nat.lt i stageStart ∨ Nat.le stageEnd i) → (Nat.lt i (a.indices 183040) ∨ Nat.le (a.indices 183049) i) → f.memory i=a.memory i)
    (dirAt:f.indices (gramDirectoryPort side)=a.indices (gramDirectoryPort side))
    (digAt:f.indices (mantissaPort side)=a.indices (mantissaPort side))
    (keys:∀u v,(u,v)∈sourceControlPairs → f.indices (permanentGeometryPort side v)=a.indices (permanentGeometryPort side v)):
    ResidentSpatialSide side (sortedLowPole E lv side d) prec T floor (f.indices (gramDirectoryPort side)) R f ∧
      IntegerGramBank n d prec R (f.indices (mantissaPort side)) f:=by
  have preserve:∀i:ℕ,Nat.lt i (a.indices 31) → Nat.le oldB i → f.memory i=a.memory i:=fun i h lo=>old i h (Or.inr (afterStage.trans lo)) (Or.inr (baseline.trans lo))
  rw [dirAt,digAt,unchanged_sorted_poles D E lv d side same]
  constructor
  · apply resident.transport up _ _ keys
    · intro i lo hi;exact preserve i (Nat.lt_of_lt_of_le hi resident.windows.room) (dir.trans lo)
    · intro i lo hi;exact preserve i hi (pool.trans lo)
  · apply banks.on_span (banks.span.trans up)
    intro i lo hi;exact preserve i (Nat.lt_of_lt_of_le hi banks.span) (digits.trans lo)
end NLARootBatch.MomentGeometry
end
