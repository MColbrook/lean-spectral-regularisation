module

public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalSignedInitializerArenaWork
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
  NLARootTerminalCompact NLARootBatch.ReferencePrecision NLARootBatch.LocalTarget

/-- This covers the actual signed initializer followed by any measured pair of caches
whose allocation ends inside the two reserved spatial regions and their published data. -/
theorem signed_and_spatial_frontier_digits {q w : ℕ} (sch : NLAFixedRankMatrix.Scheme q w) (hq : 2 ≤ q)
    {p : Parameters} {A base : CMatrix p.n} {j t d final : ℕ} {s orig : MachineState}
    (cp : IndividualCheckpoint p A base j s) (flag : s.indices 114016 = 2)
    (compact : s.indices 31 = compactEnd p.n) (rank : s.indices 107710 ≤ p.n)
    (run : execute (originalStagedStaticBatch sch) t {s with pc:=0}=some orig) (halt : Halted (originalStagedStaticBatch sch) orig)
    (added : final ≤ orig.indices 31+50000*(spatialCutoff p.n+15)*(p.n-d+1)^2) :
    Nat.clog 2 (final+1) ≤ (Nat.clog 2 (2*(2200+3*w*q^2)+851300+1)+3)*(p.L+1) := by
  obtain ⟨_,_,_,_,G,a,ready,raw,_,f,_,_,_,_,_,_,ex,hf,_,_,_,_,arena,logged,endAt,depth,space,_⟩ :=
    stopped_static_spatial_placement_with_arena sch hq cp flag
  have eq := congrArg (fun m:MachineState=>m.indices 31) (execute_halted_trace_unique _ _ _ _ _ _ run ex halt hf).2
  have n1 : 1 ≤ p.n := by have := p.order;omega
  have width : spatialCutoff p.n+15 ≤ 17*(p.n+1) := by have := actual_cutoff_linear p.n n1;omega
  have small : (p.n-d+1)^2 ≤ (p.n+1)^2 := Nat.pow_le_pow_left (by omega) _
  have amount : 50000*(spatialCutoff p.n+15)*(p.n-d+1)^2 ≤ 850000*(p.n+1)^3 := by
    calc
      _ ≤ 50000*(17*(p.n+1))*(p.n+1)^2 := by gcongr
      _ = _ := by ring
  apply staged_signed_frontier_digits compact arena logged endAt depth rank n1 (level_floors p).2.1
  change orig.indices 31=f.indices 31 at eq
  omega
end NLARootBatch.MomentGeometry
end
