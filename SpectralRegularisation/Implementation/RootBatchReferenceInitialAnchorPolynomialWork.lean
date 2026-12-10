module

public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalStoppedRankEntryWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSignedFrontierOnlyWork
public import SpectralRegularisation.Implementation.RootBatchReferencePairedStaticTariffWork
public import SpectralRegularisation.Implementation.RootAssemblyMeasuredRescanAddressWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 35000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.Log.Pack NLARootBatch.Log
  NLARootLocalStagePotential NLARootIndividualReference NLARootTerminalContinuation
  NLARootTerminalCompact NLARootBatch.ReferencePrecision NLARootBatch.LocalTarget NLARootBatch.ReferenceStarter

/-- This covers the actual signed initializer followed by any measured pair of caches
whose allocation ends inside the two reserved spatial regions and their published data. -/
theorem signed_and_spatial_frontier_polynomial {q w : ℕ} (sch : NLAFixedRankMatrix.Scheme q w) (hq : 2 ≤ q)
    {p : Parameters} {A base : CMatrix p.n} {j t d final : ℕ} {s orig : MachineState}
    (cp : IndividualCheckpoint p A base j s) (flag : s.indices 114016 = 2)
    (compact : s.indices 31 = compactEnd p.n) (rank : s.indices 107710 ≤ p.n)
    (run : execute (originalStagedStaticBatch sch) t {s with pc:=0}=some orig) (halt : Halted (originalStagedStaticBatch sch) orig)
    (added : final ≤ orig.indices 31+50000*(spatialCutoff p.n+15)*(p.n-d+1)^2) :
    final≤(853500+3*w*q^2)*(p.n+1)^3*(p.L+1) := by
  obtain ⟨_,G,a,ready,raw,f,ex,hf,arena,logged,endAt,depth,space⟩ :=
    signed_frontier_trace sch hq cp flag
  have eq := congrArg (fun m:MachineState=>m.indices 31) (execute_halted_trace_unique _ _ _ _ _ _ run ex halt hf).2
  have n1 : 1 ≤ p.n := by have := p.order;omega
  have width : spatialCutoff p.n+15 ≤ 17*(p.n+1) := by have := actual_cutoff_linear p.n n1;omega
  have small : (p.n-d+1)^2 ≤ (p.n+1)^2 := Nat.pow_le_pow_left (by omega) _
  have amount : 50000*(spatialCutoff p.n+15)*(p.n-d+1)^2 ≤ 850000*(p.n+1)^3 := by
    calc
      _ ≤ 50000*(17*(p.n+1))*(p.n+1)^2 := by gcongr
      _ = _ := by ring
  have rawSpace:=staged_compact_rescan_at_rank compact arena logged endAt depth rank
  change orig.indices 31=f.indices 31 at eq
  have post:final≤raw.indices 31+851300*(p.n+1)^3:=by omega
  have sq:(p.n+1)^2≤(p.n+1)^3:=Nat.pow_le_pow_right (by omega) (by decide)
  have hc:(p.n+1)^3≤(p.n+1)^3*(p.L+1):=Nat.le_mul_of_pos_right _ (by omega)
  calc
    final ≤ (2200+3*w*q^2)*(p.n+1)^2*(p.L+1)+851300*(p.n+1)^3 := by omega
    _ ≤ (2200+3*w*q^2)*(p.n+1)^3*(p.L+1)+851300*((p.n+1)^3*(p.L+1)) := by gcongr
    _ = _ := by ring

theorem start_static_rank_frontier_bound {q w : ℕ} (sch : NLAFixedRankMatrix.Scheme q w) (hq : 2 ≤ q)
    {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {s : MachineState}
    (cp : IndividualCheckpoint p A base j s) (flag : s.indices 114016 = 2)
    (compact : s.indices 31 = compactEnd p.n) (rank : s.indices 107710 ≤ p.n) :
    ∀ {t f},execute (startStaticRank (protectedStoppedSpatialPair sch originalRankSpatialPorts)) t {s with pc:=0}=some f →
      Halted (startStaticRank (protectedStoppedSpatialPair sch originalRankSpatialPorts)) f →
      f.indices 31≤(853500+3*w*q^2)*(p.n+1)^3*(p.L+1) :=by
  intro t0 f0 executed halted
  obtain ⟨t,v,u,h,b,G,a,ready,marked,raw,orig,out,entry,D,Q,R,X,Y,M,_,_,signedRun,signedStop,startTime,scanTime,gramsTime,signTime,bothTime,obs,sel,_,matchedW,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,actual,finished,_,_,_,anchor,front,_,_,_,_,_,_,added⟩ :=
    start_rank_after_measured_geometry sch hq cp flag
  have same := (execute_halted_trace_unique _ _ _ _ _ _ actual executed finished halted).2
  subst f0
  have addr:=signed_and_spatial_frontier_polynomial sch hq cp flag compact rank signedRun signedStop added
  rw [anchor.trans front.symm] at addr
  exact addr
end NLARootBatch.MomentGeometry
end
