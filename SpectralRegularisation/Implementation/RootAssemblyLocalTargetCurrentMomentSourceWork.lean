module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetCurrentHeadInputsWork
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

def currentSourceMeasurement:=sequenceProgram measuredLowWithGeometry measuredOriginalMoments

theorem measure_current_head_source {p:Parameters}{r l j τ F G:ℕ}{A base:CMatrix p.n}{ref ready chosen a:MachineState}
    (obs:RoundObservation p A base j ref ready chosen)(flag:chosen.indices 114016=2)
    (D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)(X:D.X₀=physicalX p.n ref)(W:D.W₀=physicalW p.n ref)
    (values:D.eigenvals=physicalValues p.n ref)(near:∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))(radB:‖D.B‖≤3/2)
    (Q R:Bool→CMatrix p.n)(floor:Bool→ℕ)(pc:a.pc=0)(radius:0<a.registers 106180)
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
    ∃(u v:ℕ)(b f:MachineState) (rank:Bool→ℕ),
      let M:=max (rank false) (rank true)
      execute currentSourceMeasurement (u+1+v) a=some f ∧ Halted currentSourceMeasurement f ∧
      RealMomentSource D z pick (queryWidth T M s+1) f ∧
      (∀side,rank side≤min (p.n-d) (numeratorWidth side r l)) ∧
      execute measuredLowWithGeometry u a=some b ∧ Halted measuredLowWithGeometry b ∧
      u≤observedLowPrice p.n p.L r+observedLowPrice p.n p.L l+1+7*lowGeometryPorts.length ∧
      localMeasurementBound T p.n (p.n-d) prec s M (rank false) (rank true) (b.indices 31) (f.indices 31) v ∧
      a.indices 31≤f.indices 31 ∧ (∀y,y<a.indices 31 → f.memory y=a.memory y):=by
  intro lv d prec hd T s qr head words books grid room heads
  obtain ⟨u,b,rank,origin,ex,hb,fee,cfg,side,limits,grow,keep⟩:=
    current_head_to_measurement_inputs obs flag D z pick W R floor pc radius pairSpan pairs head words books grid room heads
  let c:MachineState:={b with pc:=0}
  have same:MeasurementFrame b c:=⟨le_rfl,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  have cfg0:=cfg.move same
  have side0 (which:Bool):ResidentSideInput D z pick lv which d (rank which) τ (floor which) hd R (origin which) c:=
    (side which).move same rfl
  obtain ⟨v,f,go,done,realSrc,up,prefix',bounds⟩:=measured_original_moments obs flag D z pick X W values near radB Q R rank floor origin rfl qr cfg0 side0
  let out:=relocateState measuredLowWithGeometry.length f
  have measured:RealMomentSource D z pick (queryWidth T (max (rank false) (rank true)) s+1) out:=
    moment_source_same_storage realSrc rfl rfl rfl
  exact ⟨u,v,b,out,rank,execute_sequence _ _ _ _ _ _ _ ex hb go,halted_sequence _ _ _ done,measured,limits,ex,hb,fee,bounds,
    grow.trans up,fun y small=>(prefix' y (small.trans_le grow)).trans (keep y small)⟩
end NLARootBatch.LocalTarget
end
