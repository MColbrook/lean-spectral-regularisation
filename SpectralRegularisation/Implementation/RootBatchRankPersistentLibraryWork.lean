module

public import SpectralRegularisation.Implementation.RootBatchTrueRankHistoryMemoryWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredRankFromAcceptedHistoryWork
public import SpectralRegularisation.Implementation.RootBatchRankActualMomentsToSharedCountWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 85000
set_option maxHeartbeats 3200000
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision
 NLARootBatch.PrecisionGroups NLARootBatch.MomentConstruction NLAIndividualReferenceSelector NLARootIndividualReference NLARootLocalStagePotential
 NLARootBatch.OccupiedGroups NLARootBatch.GroupDriver NLAResolventTrueVectors NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.FinalQ NLARootBatch.FactoredPerturbation
open scoped Matrix.Norms.L2Operator
open NLARootBatch.ExactHead NLARootBatch.TriangularPreparation
open NLARootBatch.Pairing NLARootBatch.Gather NLARootGeneralCandidate NLARootBatch.ExactHead
open NLAFFTClientCauchyDenseTailData NLAResolventVectorAccuracy
open NLARootBatch.RankStorage
open NLARootBatch.MomentGeometry NLARootBatch.LocalTarget NLARootMixedQR NLALocalIterationMixedMomentExecutionData NLARootBatch.MomentEmbed
open NLARootBatch.ActualTrial NLARootBatch.Proxy NLARootBatch.Packed
/-- Fixed reference information as used at the beginning of each measured rank. -/
structure RankLibraries {p:Parameters}{or ol:ℕ}(D:SourceData p.n or ol)(X W Q R U V:CMatrix p.n)(poles:Fin p.n→ℂ)
    (lv:Fin p.n→ℕ)(d τ G finish:ℕ)(q:Bool→ℕ→ℕ)(entries:Bool→ℕ→ℕ→ℂ)(floors:Bool→ℕ)
    (digits:Bool→ℕ→ℕ→ℤ)(s:MachineState):Prop where
  fact:CachedReferenceFactors lv X W s Q R U V q entries
  head:ReferenceHeadView lv X W poles (fun side=>if side then V else R) d (s.indices 180013) s
  directory:SignGroupDirectory (orderedLevel lv) s
  signs:OriginalReferenceCaches s lv X W poles (s.indices 180013)
  penalty:StoredPenaltyPlanes p.n (fieldBits p) (penaltyHeight p:ℤ) digits s
  original:s.indices 120002+2*p.n*p.n≤G ∧ s.indices 120003+2*p.n*p.n≤G ∧ s.indices 120004+2*p.n≤G
  boundaries:finish≤s.indices 114003 ∧ finish≤s.indices 114352 ∧ finish≤s.indices 180013 ∧ finish≤s.indices 183040
  dense:∀side,finish≤s.indices (trianglePort side) ∧ s.indices (trianglePort side)+2*(p.n*p.n)≤s.indices 183040
  signLocations:∀side,s.indices 183049≤s.indices (referenceSignCachePort side)
  penaltyLocations:∀side,s.indices 183049≤s.indices (colSlot side) ∧ s.indices 183049≤s.indices (biasSlot side)
  spatial:SpatialBankWords p.n d τ (momentPrecision τ p.n) s
  grids:∀side,ResidentSpatialSide side (sortedLowPole D lv side d) (momentPrecision τ p.n) (τ+14)
     (floors side) (s.indices (gramDirectoryPort side)) (extendR (if side then V else R)) s
  integers:∀side,IntegerGramBank p.n d (momentPrecision τ p.n) (extendR (if side then V else R)) (s.indices (mantissaPort side)) s
  positions:∀side,s.indices 183049≤s.indices (gramDirectoryPort side) ∧ s.indices 183049≤floors side ∧ s.indices 183049≤s.indices (mantissaPort side)
  baseline:StoredMatrix (X*diagonal poles*W) 120001 s
  oldMatrix:s.indices 120001+2*p.n*p.n≤G
  oldProxy:s.indices 118000+2*(p.n*p.n)≤G

theorem RankLibraries.transport {p:Parameters}{or ol:ℕ}{D:SourceData p.n or ol}{X W Q R U V:CMatrix p.n}{v:Fin p.n→ℂ}
    {lv:Fin p.n→ℕ}{d τ G finish:ℕ}{q:Bool→ℕ→ℕ}{entries:Bool→ℕ→ℕ→ℂ}{floors:Bool→ℕ}{digits:Bool→ℕ→ℕ→ℤ}
    {s f:MachineState}(ref:RankLibraries (p:=p) D X W Q R U V v lv d τ G finish q entries floors digits s)
    (growth:s.indices 31≤f.indices 31)(memory:StaticRankMemory (orderedLevel lv) G finish s f)
    (hp:∀i∈persistentHeadPorts,f.indices i=s.indices i)
    (keep:∀i∈sourceAndDirectoryPorts,f.indices i=s.indices i ∧ f.registers i=s.registers i):
    RankLibraries (p:=p) D X W Q R U V v lv d τ G finish q entries floors digits f :=by
  have K : ∀j∈sourceToAtlasPorts,j∈sourceAndDirectoryPorts:=by decide +kernel
  have realGeom:=geometry_at_next_rank ref.fact ref.head ref.directory ref.signs ref.penalty
    ref.original.1 ref.original.2.1 ref.original.2.2 ref.boundaries.1 ref.boundaries.2.1 ref.boundaries.2.2.1
    ref.dense ref.signLocations ref.penaltyLocations growth hp (fun i hi=>keep i (K i hi)) memory.before memory.middle memory.after memory.descriptors
  obtain ⟨ft,hd,dr,ss,pn⟩:=realGeom
  have pos:=ref.positions
  have di(side):f.indices (gramDirectoryPort side)=s.indices (gramDirectoryPort side):=(keep _ (by cases side <;> decide)).1
  have bi(side):f.indices (mantissaPort side)=s.indices (mantissaPort side):=(keep _ (by cases side <;> decide)).1
  have slot:f.indices 183049=s.indices 183049:=(keep _ (by decide)).1
  have shared(side):ResidentSpatialSide side (sortedLowPole D lv side d) (momentPrecision τ p.n) (τ+14)
      (floors side) (f.indices (gramDirectoryPort side)) (extendR (if side then V else R)) f ∧
      IntegerGramBank p.n d (momentPrecision τ p.n) (extendR (if side then V else R)) (f.indices (mantissaPort side)) f :=by
    rw [di,bi]
    have old:=ref.grids side
    constructor
    · apply old.transport growth
      · intro i lo hi;exact memory.after i ((pos side).1.trans lo) (Nat.lt_of_lt_of_le hi old.windows.room)
      · intro i lo hi;exact memory.after i ((pos side).2.1.trans lo) hi
      · intro u v huv
        apply (keep _ ?_).1
        simp only [sourceControlPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at huv
        rcases huv with h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩:=h <;> cases side <;> decide
    · have bk:=ref.integers side
      exact bk.on_span (bk.span.trans growth) (fun i lo hi=>memory.after i ((pos side).2.2.trans lo) (hi.trans_le bk.span))
  have sw:=ref.spatial
  constructor
  · exact ft
  · exact hd
  · exact dr
  · exact ss
  · exact pn
  · rw [hp 120002 (by decide),hp 120003 (by decide),hp 120004 (by decide)];exact ref.original
  · rw [hp 114003 (by decide),hp 114352 (by decide),(keep 180013 (by decide)).1,(keep 183040 (by decide)).1];exact ref.boundaries
  · intro side;rw [hp _ (by cases side <;> decide),(keep 183040 (by decide)).1];exact ref.dense side
  · intro side;rw [slot,(keep _ (by cases side <;> decide)).1];exact ref.signLocations side
  · intro side;rw [slot,(keep _ (by cases side <;> decide)).1,(keep _ (by cases side <;> decide)).1];exact ref.penaltyLocations side
  · exact ⟨(hp _ (by decide)).trans sw.dimension,(hp _ (by decide)).trans sw.cutoff,((keep _ (by decide)).1).trans sw.requested,
      ((keep _ (by decide)).1).trans sw.threshold,((keep _ (by decide)).1).trans sw.depth,((keep _ (by decide)).1).trans sw.terms,
      ((keep _ (by decide)).1).trans sw.width,((keep _ (by decide)).1).trans sw.bits,((keep _ (by decide)).2).trans sw.mesh,
      ((keep _ (by decide)).2).trans sw.shift,((keep _ (by decide)).2).trans sw.radix⟩
  · exact fun side=>(shared side).1
  · exact fun side=>(shared side).2
  · intro side;rw [slot,di,bi];exact pos side
  · exact before_stage_matrix ref.baseline (keep _ (by decide)).1 growth ref.oldMatrix memory.before
  · rw [(keep 120001 (by decide)).1];exact ref.oldMatrix
  · rw [(keep 118000 (by decide)).1];exact ref.oldProxy
end NLARootBatch.ReferenceStarter
end
