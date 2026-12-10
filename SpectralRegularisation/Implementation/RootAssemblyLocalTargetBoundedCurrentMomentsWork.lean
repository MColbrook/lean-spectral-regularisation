module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetCurrentMomentSourceWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetCurrentHeadLowSpaceWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetLowPairPriceWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetFinalClockWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetOriginalMomentSourceWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetMomentInputWordsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceDynamicAtlasClaimWork
public import SpectralRegularisation.Implementation.RootBatchHeadReferenceMemoryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 3200000
namespace NLARootBatch.LocalTarget
open Matrix DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLAResolventTrueVectors NLARootGeneralCandidate
 NLARootBatch.Packed NLARootBatch.Gather NLARootBatch.ExactHead NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision
 NLARootBatch.PrecisionGroups NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector NLARootBatch.OccupiedGroups
 NLARootBatch.MomentConstruction NLARootBatch.MomentEmbed NLAFFTClientCauchyDenseCanonicalData NLAResolventVectorAccuracy
 NLARootMixedQR NLALocalIterationMixedMomentExecutionData NLARootBatch.TriangularPreparation
open scoped Matrix.Norms.L2Operator
open NLABalancedRecoveryStageSequence

theorem bounded_current_moments {p:Parameters}{r l j τ F G:ℕ}{A base:CMatrix p.n}{ref ready chosen a:MachineState}
    (obs:RoundObservation p A base j ref ready chosen)(flag:chosen.indices 114016=2)
    (D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)(X:D.X₀=physicalX p.n ref)(W:D.W₀=physicalW p.n ref)
    (values:D.eigenvals=physicalValues p.n ref)(near:∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))(radB:‖D.B‖≤3/2)
    (Q R:Bool→CMatrix p.n)(floor:Bool→ℕ)(history:ℕ)(rn:r≤p.n)(ln:l≤p.n)(rc:r≤history+1)(lc:l≤history+1)(pc:a.pc=0)(radius:0<a.registers 106180)
    (pairSpan:a.indices 140017+2*p.n≤a.indices 31)
    (pairs:∀i:Fin p.n,memWord a.memory (a.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i)):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let d:=highCount (orderedLevel lv) τ
    let prec:=momentPrecision τ p.n
    let hd:=high_count_le (orderedLevel lv) τ
    let T:=τ+14
    let s:=taylorDepth τ p.n
    (∀side,QRPrefix le_rfl (fun i=>observedSource side (physicalX p.n ref) (physicalW p.n ref) (sortedPermutation lv i))
      (fun i=>2^orderedLevel lv i) (Q side) (R side)) →
    HeadMemory D z pick lv R d F G a → SpatialBankWords p.n d τ prec a →
    (∀side,ResidentSpatialSide side (sortedLowPole D lv side d) prec T (floor side)
      (a.indices (gramDirectoryPort side)) (extendR (R side)) a) →
    (∀side,IntegerGramBank p.n d prec (extendR (R side)) (a.indices (mantissaPort side)) a) →
    (∀side,a.indices (headPort side)+p.n≤a.indices 31) →
    (∀side (i:Fin p.n),a.memory (a.indices (leasedSlot side)+i.val)=selectedHeadValue D z pick lv R hd side i) →
    ∃(t:ℕ)(f:MachineState)(rank:Bool→ℕ),
      let M:=max (rank false) (rank true)
      execute currentSourceMeasurement t a=some f ∧ Halted currentSourceMeasurement f ∧
      RealMomentSource D z pick (queryWidth T M s+1) f ∧
      (∀side,rank side≤min (p.n-d) (numeratorWidth side r l)) ∧
      t≤16000*(p.n+1)*(history+2)^2*(p.L+1)+1+
        measuredSourceClock T p.n (p.n-d) prec s (rank false) (rank true) (a.indices 31+400*(p.n+1)^2) ∧
      a.indices 31≤f.indices 31 ∧ f.indices 31≤a.indices 31+400*(p.n+1)^2+measuredSourceAllocation p.n (p.n-d) T s M ∧
      (∀y,y<a.indices 31 → f.memory y=a.memory y):=by
  intro lv d prec hd T s qr head words books grid room heads
  obtain ⟨u,v,b,f,rank,run,hf,source,limits,stage,hb,bill,charges,up,old⟩:=
    measure_current_head_source obs flag D z pick X W values near radB Q R floor pc radius pairSpan pairs qr head words books grid room heads
  have approx:=current_head_low_space obs flag D z pick W R pc hd rn ln head stage hb
  obtain ⟨time,space⟩:=measurement_bounds_in_initial_state charges
  have after:=time.trans (measured_source_clock_mono T p.n (p.n-d) prec s (rank false) (rank true) approx)
  have before:=bill.trans (observed_low_pair_budget p.n p.L history r l rc lc)
  exact ⟨u+1+v,f,rank,run,hf,source,limits,Nat.add_le_add (Nat.add_le_add_right before 1) after,up,
    space.trans (Nat.add_le_add_right approx _),old⟩
end NLARootBatch.LocalTarget
end
