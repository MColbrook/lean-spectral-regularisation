module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetResidentInputsWork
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
theorem current_head_to_measurement_inputs {p:Parameters}{r l j τ F G:ℕ}{A base:CMatrix p.n}{ref ready chosen a:MachineState}
    (obs:RoundObservation p A base j ref ready chosen)(flag:chosen.indices 114016=2)
    (D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)(W:D.W₀=physicalW p.n ref)
    (R:Bool→CMatrix p.n)(floor:Bool→ℕ)(pc:a.pc=0)(radius:0<a.registers 106180)
    (pairSpan:a.indices 140017+2*p.n≤a.indices 31)
    (pairs:∀i:Fin p.n,memWord a.memory (a.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i)):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let d:=highCount (orderedLevel lv) τ
    let prec:=momentPrecision τ p.n
    let hd:=high_count_le (orderedLevel lv) τ
    HeadMemory D z pick lv R d F G a → SpatialBankWords p.n d τ prec a →
    (∀side,ResidentSpatialSide side (sortedLowPole D lv side d) prec (τ+14) (floor side)
      (a.indices (gramDirectoryPort side)) (extendR (R side)) a) →
    (∀side,IntegerGramBank p.n d prec (extendR (R side)) (a.indices (mantissaPort side)) a) →
    (∀side,a.indices (headPort side)+p.n≤a.indices 31) →
    (∀side (i:Fin p.n),a.memory (a.indices (leasedSlot side)+i.val)=selectedHeadValue D z pick lv R hd side i) →
    ∃(t:ℕ)(f:MachineState) (rank:Bool→ℕ) (origin:Bool→MachineState),
      execute measuredLowWithGeometry t a=some f ∧ Halted measuredLowWithGeometry f ∧
      t≤observedLowPrice p.n p.L r+observedLowPrice p.n p.L l+1+7*lowGeometryPorts.length ∧
      MomentInputWords D z pick d τ (max (rank false) (rank true)) f ∧
      (∀side,ResidentSideInput D z pick lv side d (rank side) τ (floor side) hd R (origin side) f) ∧
      (∀side,rank side≤min (p.n-d) (numeratorWidth side r l)) ∧
      a.indices 31≤f.indices 31 ∧ (∀i,i<a.indices 31 → f.memory i=a.memory i):=by
  intro lv d prec hd head words books grid room heads
  obtain ⟨t,f,rank,origin,run,done,fee,low,grow,keep,ports⟩:=compute_low_with_geometry obs flag D W z pick a pc
    words.dimension words.cutoff hd head.numer head.bound head.raw head.source
  have node:f.indices 113707=a.indices 113707:=(ports _ (by decide)).1
  have pair:f.indices 140017=a.indices 140017:=(ports _ (by decide)).1
  have nodeTable:=head.nodes.move node grow keep
  have cfg:MomentInputWords D z pick d τ (max (rank false) (rank true)) f:=by
    refine ⟨(ports _ (by decide)).1.trans words.dimension,?_,(ports _ (by decide)).1.trans words.terms,
      (ports _ (by decide)).1.trans words.width,(ports _ (by decide)).1.trans words.bits,
      (ports _ (by decide)).2.trans words.mesh,(ports _ (by decide)).2.trans words.shift,
      (ports _ (by decide)).2.trans words.radix,nodeTable.span,by rw [pair];exact pairSpan.trans grow,
      fun i=>congrFun nodeTable.data i,?_,?_⟩
    · exact congrArg₂ max (low false).rank (low true).rank
    · intro i;rw [pair]
      exact (NLARootBatch.MomentEmbed.read_before keep (by have:=i.isLt;omega)).trans (pairs i)
    · rw [(ports 106180 (by decide)).2];exact radius
  refine ⟨t,f,rank,origin,run,done,fee,cfg,?_,fun side=>(low side).data.rank,grow,keep⟩
  intro side
  have gp:f.indices (gramDirectoryPort side)=a.indices (gramDirectoryPort side):=(ports _ (by cases side <;>decide)).1
  have mp:f.indices (mantissaPort side)=a.indices (mantissaPort side):=(ports _ (by cases side <;>decide)).1
  have hp:f.indices (headPort side)=a.indices (headPort side):=(ports _ (by cases side <;>decide)).1
  have lp:f.indices (leasedSlot side)=a.indices (leasedSlot side):=(ports _ (by cases side <;>decide)).1
  have src:=books side
  obtain ⟨start,live,saved⟩:=src.query
  have sameKeys:∀u v,(u,v)∈sourceControlPairs → f.indices (permanentGeometryPort side v)=a.indices (permanentGeometryPort side v):=by
    have facts:∀q∈sourceControlPairs,permanentGeometryPort side q.2∈lowGeometryPorts:=by cases side <;>decide +kernel
    exact fun u v h=>(ports _ (facts (u,v) h)).1
  obtain ⟨wins,book⟩:=resident_after_unchanged_regions src.windows saved grow
    (fun i _ h=>keep i (Nat.lt_of_lt_of_le h src.windows.room)) (fun i _ h=>keep i h) sameKeys
  refine ⟨low side,?_,?_,?_,?_⟩
  · rw [gp];exact ⟨wins,start,live,book⟩
  · rw [mp];exact (grid side).copy grow keep
  · rw [hp];exact (room side).trans grow
  · intro i
    have eq:leasedSlot side=headPort side:=by cases side <;>rfl
    have small:a.indices (leasedSlot side)+i.val < a.indices 31:=by rw [eq];have:=room side;have:=i.isLt;omega
    rw [lp,keep _ small];exact heads side i
end NLARootBatch.LocalTarget
end
