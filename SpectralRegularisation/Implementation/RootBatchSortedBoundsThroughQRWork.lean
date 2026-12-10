module

public import SpectralRegularisation.Implementation.RootAssemblyQRBothFactorsFromBatchWork
public import SpectralRegularisation.Implementation.RootBatchFreshMetadataAndNormBoundsWork
public import SpectralRegularisation.Implementation.RootBatchImmutableFactorCacheWork
public import SpectralRegularisation.Implementation.RootAssemblyQRDirectoryBothFactorsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedDirectoryEntryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferencePrecisionMachine NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups
  NLARootBatch.Packed NLARootRecurrentSelector NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator InnerProduct

set_option maxHeartbeats 15000000
set_option maxRecDepth 65536
open NLANaturalIndexCode NLARootBatch.MomentConstruction
theorem measured_reference_cache_addresses {p:Parameters} {A base:CMatrix p.n} {j v T:ℕ} {s ready selected h:MachineState}
    (obs:RoundObservation p A base j s ready selected)(controls:RoundControls p s)
    (scan:execute secondSelector v {s with pc:=0}=some selected)(done:Halted secondSelector selected)(flag:selected.indices 114016=2)
    (actual:execute actualBatchFactors T {selected with pc:=0}=some h)(halted:Halted actualBatchFactors h):
    s.indices 31≤h.indices 114003 ∧ s.indices 31≤h.indices 114352 ∧ s.indices 31≤h.indices 180013:=by
  let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
  obtain ⟨t,u,ordered,d,_,_,directory,dh,dir,ptr,source,_,_,_,loNorm,loSort,loGroups⟩:=fresh_directory_from_batch_exit obs controls scan done flag
  let z:MachineState:={d with pc:=0}
  have view:=source.transport (g:=z) source.live (fun _ _=>rfl) (fun _ _=>rfl)
  have cert:DirectoryComplete (orderedLevel levels) (ordered.indices 31) (ordered.indices 31+5*p.n) ordered.memory z:=
    ⟨dir.count,dir.cursor,dir.rows,dir.memory,dir.frontier⟩
  obtain ⟨w,g,Q,R,U,V,go,stop,_,_,_,_,_,_,_,_,ptr',_,_,_,_,_⟩:=factors_after_directory obs flag z rfl ordered.memory view cert ptr
  have both:=execute_sequence sortedDirectoryProgram factorDirectory {selected with pc:=0} d g (t+1+u) w directory dh go
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ actual both halted (halted_sequence _ _ _ stop)).2
  have safe:avoidsIndexSet factorDirectory ([114003,114352]:List ℕ).contains:=by unfold avoidsIndexSet;decide +kernel
  have nrm:g.indices 114003=d.indices 114003:=index_set_frame _ _ safe go (show ([114003,114352]:List ℕ).contains 114003=true by decide)
  have idx:g.indices 114352=d.indices 114352:=index_set_frame _ _ safe go (show ([114003,114352]:List ℕ).contains 114352=true by decide)
  rw [eq];change s.indices 31≤g.indices 114003 ∧ s.indices 31≤g.indices 114352 ∧ s.indices 31≤g.indices 180013
  rw [nrm,idx,ptr',←ptr];exact ⟨loNorm,loSort,loGroups⟩
end NLARootMixedQR
end
