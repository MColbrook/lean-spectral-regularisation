module

public import SpectralRegularisation.Implementation.RootBatchReferenceStoppedSpatialFrontierDigitsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedStaticPairBillWork
public import SpectralRegularisation.Implementation.RootBatchStaticInitializationClockBoundsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.Log.Pack NLARootBatch.Log NLARootBatch.MomentConstruction
 NLARootLocalStagePotential NLARootIndividualReference NLARootTerminalContinuation NLARootTerminalCompact
 NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
 NLAIndividualReferenceSelector NLARootBatch.ReferenceStarter NLARootBatch.Packed NLARootBatch.Proxy

def stoppedSetupCoefficient (q w:ℕ):ℕ :=
  (4*NLARootOldPoleOuterProduct.coefficient q w+7*(signSetupSaves.length+proxySetupSaves.length)+1000000000)+staticPairCoefficient+23

/-- All charges start at the genuine compacted flag-two checkpoint. Both measured
spatial caches and the saved log anchor are installed by this same halted execution. -/
theorem price_stopped_spatial_setup {q w : ℕ} (sch : NLAFixedRankMatrix.Scheme q w) (hq : 2 ≤ q)
    {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {s : MachineState}
    (cp : IndividualCheckpoint p A base j s) (flag : s.indices 114016 = 2)
    (compact : s.indices 31 = compactEnd p.n) (rank : s.indices 107710 ≤ p.n) :
    ∃ t f, execute (startStaticRank (protectedStoppedSpatialPair sch originalRankSpatialPorts)) t {s with pc:=0}=some f ∧
      Halted (startStaticRank (protectedStoppedSpatialPair sch originalRankSpatialPorts)) f ∧
      f.indices 194050=f.indices 31 ∧
      Nat.clog 2 (f.indices 31+1) ≤ (Nat.clog 2 (2*(2200+3*w*q^2)+851300+1)+3)*(p.L+1) ∧
      t ≤ stoppedSetupCoefficient q w*p.n^2*(spatialCutoff p.n+14)*(p.L+1) := by
  obtain ⟨t,v,u,h,b,G,a,ready,marked,raw,orig,out,entry,D,Q,R,X,Y,M,_,_,signedRun,signedStop,startTime,scanTime,gramsTime,signTime,bothTime,obs,sel,_,matchedW,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,actual,finished,_,_,_,anchor,front,_,_,_,_,_,_,added⟩ :=
    start_rank_after_measured_geometry sch hq cp flag
  let levels := orderedLevel (fun i:Fin p.n=>recordLevel p.L (weight ready i))
  let τ := spatialCutoff p.n
  let d := highCount levels τ
  let C := NLARootOldPoleOuterProduct.coefficient q w
  let g := 7*(signSetupSaves.length+proxySetupSaves.length)
  let E := p.n^2*(τ+14)*(p.L+1)
  have n1 : 1 ≤ p.n := by have := p.order;omega
  have E1 : 1 ≤ E := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ n1) (by omega)) (by omega)
  have initial : t+1+v+1+u+1+h ≤ stoppedStaticInitializationClock C g p.n p.L (groupCount levels) d τ := by
    unfold stoppedStaticInitializationClock
    dsimp only [C,g,τ,d,levels]
    omega
  have bound := stopped_static_initialization_clock_bound C g p.n p.L (groupCount levels) d τ n1
    p.level_positive (count_le_dimension _) (high_count_le _ _) (level_floors p).2.1
  have signedBill : t+1+v+1+u+1+h ≤ (4*C+g+1000000000)*E := by
    simpa only [E,mul_assoc] using initial.trans bound
  have paired := observed_static_pair_bill obs sel D matchedW (high_count_le levels τ)
  have extraBill : b ≤ staticPairCoefficient*E := by
    simpa only [E,τ,mul_assoc] using bothTime.trans paired
  have exactAnchor := anchor.trans front.symm
  have addr := signed_and_spatial_frontier_digits sch hq cp flag compact rank signedRun signedStop added
  rw [exactAnchor] at addr
  refine ⟨_,entry,actual,finished,exactAnchor,addr,?_⟩
  have total : t+1+v+1+u+1+h+1+b+22 ≤ ((4*C+g+1000000000)+staticPairCoefficient+23)*E := by
    nlinarith only [signedBill,extraBill,E1]
  simpa only [stoppedSetupCoefficient,E,C,g,τ,mul_assoc] using total
end NLARootBatch.MomentGeometry
end
