module

public import SpectralRegularisation.Implementation.RootBatchRankWitnessesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceAnchoredCheckpointSpatialWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSignedOperandsOnHaltedRunWork
public import SpectralRegularisation.Implementation.RootAssemblyMeasuredSignedDenseIntervalsWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPenaltyTablePreservationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 65000
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision
 NLARootBatch.PrecisionGroups NLARootBatch.MomentConstruction NLAIndividualReferenceSelector NLARootIndividualReference NLARootLocalStagePotential
 NLARootBatch.OccupiedGroups NLARootBatch.GroupDriver NLAResolventTrueVectors NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.FinalQ
 NLARootBatch.ExactHead NLARootBatch.TriangularPreparation NLARootBatch.Gather NLARootBatch.MomentGeometry NLARootBatch.LocalTarget NLARootMixedQR
 NLARootBatch.ActualTrial NLARootBatch.Proxy NLARootBatch.Packed NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator

def rankZeroSourceFields : List ℕ :=
  (growingReferencePorts ++ factorCachePorts ++ persistentHeadPorts ++ retainedSigningPorts ++
    [130800,131161,131162,131163,131164,131165,131160,183040,183049,120001,118000,106180,90000]).eraseDups

theorem rank_zero_source_fields {a f s:MachineState}
    (protect : ∀ i∈safeSpatialGuards (183049::originalRankSpatialPorts), f.indices i=a.indices i ∧ f.registers i=a.registers i)
    (indices : ∀i:ℕ,6 < i → i < 220000 → i∉[107700,107710,130801,194050] → s.indices i=f.indices i)
    (reals : ∀i:ℕ,i < 220000 → i∉[107700,107710] → s.registers i=f.registers i) :
    ∀i∈rankZeroSourceFields,s.indices i=a.indices i ∧ s.registers i=a.registers i :=by
  have covers : ∀i∈rankZeroSourceFields,i∈safeSpatialGuards (183049::originalRankSpatialPorts) ∧
      6 < i ∧ i < 220000 ∧ i∉[107700,107710,130801,194050] ∧ i∉[107700,107710] :=by decide +kernel
  intro i hi
  obtain ⟨allowed,lo,top,noix,noreg⟩:=covers i hi
  obtain ⟨nx,rx⟩:=protect i allowed
  exact ⟨(indices i lo top noix).trans nx,(reals i top noreg).trans rx⟩

theorem rank_zero_static_arrays {n d G:ℕ}{lv:Fin n→ℕ}{X W Q R U V:CMatrix n}{vals:Fin n→ℂ}{a f:MachineState}
    {q:Bool→ℕ→ℕ}{entries:Bool→ℕ→ℕ→ℂ}{bits:ℕ}{H:ℤ}{digits:Bool→ℕ→ℕ→ℤ}
    (fac:CachedReferenceFactors lv X W a Q R U V q entries)
    (head:ReferenceHeadView lv X W vals (fun side=>if side then V else R) d (a.indices 180013) a)
    (dir:SignGroupDirectory (orderedLevel lv) a)(sign:OriginalReferenceCaches a lv X W vals (a.indices 180013))
    (pen:StoredPenaltyPlanes n bits H digits a)(matrix:StoredMatrix (X*diagonal vals*W) 120001 a)
    (room:a.indices 120001+2*n*n≤G)(Gtop:G≤a.indices 31)
    (grow:a.indices 31≤f.indices 31)(old:∀i,i<a.indices 31 → f.memory i=a.memory i)
    (fields:∀i∈rankZeroSourceFields,f.indices i=a.indices i ∧ f.registers i=a.registers i) :
    CachedReferenceFactors lv X W f Q R U V q entries ∧
    ReferenceHeadView lv X W vals (fun side=>if side then V else R) d (f.indices 180013) f ∧
    SignGroupDirectory (orderedLevel lv) f ∧ OriginalReferenceCaches f lv X W vals (f.indices 180013) ∧
    StoredPenaltyPlanes n bits H digits f ∧ StoredMatrix (X*diagonal vals*W) 120001 f :=by
  have I (i:ℕ)(hi:i∈rankZeroSourceFields):f.indices i=a.indices i:=(fields i hi).1
  have fp:∀i∈factorCachePorts,i∈rankZeroSourceFields:=by decide +kernel
  have hp:∀i∈persistentHeadPorts,i∈rankZeroSourceFields:=by decide +kernel
  have sp:∀i∈retainedSigningPorts,i∈rankZeroSourceFields:=by decide +kernel
  have pi:∀i∈([130800,131161,131162,131163,131164,131165]:List ℕ),i∈rankZeroSourceFields:=by decide +kernel
  have pr:∀i∈([131160,131161,131162]:List ℕ),i∈rankZeroSourceFields:=by decide +kernel
  refine ⟨cached_factors_after_prefix fac (fun i hi=>I i (fp i hi)) grow old,?_,dir.retain (I _ (by decide)) (I _ (by decide)) grow old,?_,?_,?_⟩
  · rw [I 180013 (by decide)];exact head.move grow old (fun i hi=>I i (hp i hi))
  · rw [I 180013 (by decide)];exact sign.transport grow old (fun i hi=>I i (sp i hi))
  · exact pen.transport grow old (fun i hi=>I i (pi i hi)) (fun i hi=>(fields i (pr i hi)).2)
  · exact before_stage_matrix matrix (I _ (by decide)) grow room (fun i hi=>old i (hi.trans_le Gtop))
end NLARootBatch.ReferenceStarter
end
