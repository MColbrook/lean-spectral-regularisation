module

public import SpectralRegularisation.Implementation.RootBatchStableCachesFollowingCommitWork
public import SpectralRegularisation.Implementation.RootBatchOriginalDirectorySplitReadWork
public import SpectralRegularisation.Implementation.RootBatchOriginalReferenceSplitReadWork
public import SpectralRegularisation.Implementation.RootBatchSignCachesThroughMutableRankWork
public import SpectralRegularisation.Implementation.RootBatchRetainedDenseHeadAfterGroupWritesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
 NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.Packed
 NLAIndividualReferenceSelector NLARootMixedQR NLARootBatch.TriangularPreparation NLARootBatch.OccupiedGroups
 NLARootBatch.GroupDriver NLARootBatch.FinalQ NLAResolventTrueVectors NLARootBatch.MomentConstruction NLARootBatch.Log.Pack
 NLARootBatch.ExactHead NLARootBatch.Proxy

theorem geometry_after_real_commit {n d G finish bits : ℕ}{Ht : ℤ}{lv : Fin n→ℕ}{X W Q R U V : CMatrix n}{v : Fin n→ℂ}{s f : MachineState}
    {q : Bool→ℕ→ℕ}{raw : Bool→ℕ→ℕ→ℂ}{digits : Bool→ℕ→ℕ→ℤ}
    (ref : CachedReferenceFactors lv X W s Q R U V q raw)
    (head : ReferenceHeadView lv X W v (fun side=>if side then V else R) d (s.indices 180013) s)
    (dir : SignGroupDirectory (orderedLevel lv) s)(sign : OriginalReferenceCaches s lv X W v (s.indices 180013))
    (pen : StoredPenaltyPlanes n bits Ht digits s)
    (origX : s.indices 120002+2*n*n≤G)(origW : s.indices 120003+2*n*n≤G)(origV : s.indices 120004+2*n≤G)
    (normLow : finish≤s.indices 114003)(sortLow : finish≤s.indices 114352)(dirLow : finish≤s.indices 180013)
    (dense : ∀ side, finish≤s.indices (trianglePort side) ∧ s.indices (trianglePort side)+2*(n*n)≤s.indices 183040)
    (signHigh : ∀side,s.indices 183049≤s.indices (referenceSignCachePort side))
    (penHigh : ∀side,s.indices 183049≤s.indices (colSlot side) ∧ s.indices 183049≤s.indices (biasSlot side))
    (up : s.indices 31≤f.indices 31) (hp : ∀i∈persistentHeadPorts,f.indices i=s.indices i)
    (ports : ∀i∈libraryPorts sourceToAtlasPorts,f.indices i=s.indices i ∧ f.registers i=s.registers i)
    (bottom : ∀x,x<G → f.memory x=s.memory x) (middle : ∀x,finish≤x → x<s.indices 183040 → f.memory x=s.memory x)
    (tail : ∀x,s.indices 183049≤x → x<s.indices 31 → f.memory x=s.memory x)
    (mask : ∀x,s.indices 183040≤x → x<s.indices 31 → (∀(side : Bool)(g : Fin (groupCount (orderedLevel lv))) i,isThinOffset i →
       x≠(if side then s.indices 183041 else s.indices 183040)+21*g.val+i) → f.memory x=s.memory x):
    CachedReferenceFactors lv X W f Q R U V q raw ∧
    ReferenceHeadView lv X W v (fun side=>if side then V else R) d (f.indices 180013) f ∧
    SignGroupDirectory (orderedLevel lv) f ∧ OriginalReferenceCaches f lv X W v (f.indices 180013) ∧ StoredPenaltyPlanes n bits Ht digits f:=by
  have full:=ref.metadata
  change s.indices 180013+5*n≤s.indices 183040 at full
  have cap:=count_le_dimension (orderedLevel lv)
  have geometry:s.indices 180013+5*groupCount (orderedLevel lv)≤s.indices 183040:=by omega
  have base:s.indices 180013≤s.indices 183040:=by omega
  have ptr:= (ports 180013 (by decide)).1
  have frame(i : ℕ)(hi : i∈[114003,114352,120002,120003,120004]):f.indices i=s.indices i:=by
    apply hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide
  have src:=head.source.across_rank_history (head.source.live.trans up) bottom (fun x hx lt=>middle x hx (lt.trans_le base)) origX origW origV normLow sortLow frame
  have H:=head.after_group_refresh up src (hp _ (by decide)) (hp _ (by decide)) (fun side=>hp _ (by cases side <;>decide))
    (fun side x low high=>middle x ((dense side).1.trans low) (high.trans_le (dense side).2))
  have Dg:=directory_from_row_span dir up (ports _ (by decide)).1 ptr (fun x hx lt=>middle x (dirLow.trans hx) (lt.trans_le geometry))
  have ix(i : ℕ)(hi : i∈factorCachePorts):f.indices i=s.indices i:=by
    apply (ports i ?_).1
    simp only [factorCachePorts,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide
  have signF:=sign.after_real_commit src ((hp _ (by decide)).trans head.dim) geometry signHigh ports up
    (fun x lo hi=>middle x (dirLow.trans lo) hi) tail
  exact ⟨cached_factors_on_rank ref ix up mask,ptr.symm ▸ H,Dg,ptr.symm ▸ signF,pen.after_real_commit up penHigh ports tail⟩
end NLARootBatch.ReferenceStarter
end
