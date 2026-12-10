module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetBoundedMeasuredSideWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetResidentInputsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetMomentInputWordsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSavedGeometryFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3200000
namespace NLARootBatch.LocalTarget
open Matrix DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLAResolventTrueVectors NLARootGeneralCandidate
 NLARootBatch.Packed NLARootBatch.Gather NLARootBatch.ExactHead NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision
 NLARootBatch.PrecisionGroups NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector NLARootBatch.OccupiedGroups
 NLARootBatch.MomentConstruction NLARootBatch.MomentEmbed NLAFFTClientCauchyDenseCanonicalData NLAResolventVectorAccuracy
 NLARootMixedQR NLALocalIterationMixedMomentExecutionData
open NLANaturalIndexCode NLARootBatch.TriangularPreparation NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator
def boundedResidentTargetPass(side:Bool):=sequenceProgram (program (persistentGeometryCopies side true)) (boundedAtlasAndLocalBanks side)
theorem bounded_resident_targets {p:Parameters}{r l k j τ M floor:ℕ}{A base:CMatrix p.n}{ref ready chosen origin a:MachineState}
    (obs:RoundObservation p A base j ref ready chosen)(flag:chosen.indices 114016=2)
    (D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)(X:D.X₀=physicalX p.n ref)(W:D.W₀=physicalW p.n ref)
    (values:D.eigenvals=physicalValues p.n ref)(near:∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))(radB:‖D.B‖≤3/2)
    (side:Bool)(Q:CMatrix p.n)(R:Bool→CMatrix p.n)(pc:a.pc=0)(positive:1≤M):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let d:=highCount (orderedLevel lv) τ
    let N:=p.n-d
    let T:=τ+14
    let s:=taylorDepth τ p.n
    let m:=queryWidth T M s
    let prec:=momentPrecision τ p.n
    QRPrefix le_rfl (fun i=>observedSource side (physicalX p.n ref) (physicalW p.n ref) (sortedPermutation lv i))
      (fun i=>2^orderedLevel lv i) Q (R side) →
    MomentInputWords D z pick d τ M a →
    ResidentSideInput D z pick lv side d k τ floor (high_count_le (orderedLevel lv) τ) R origin a →
    ∃t f,execute (boundedResidentTargetPass side) t a=some f ∧ Halted (boundedResidentTargetPass side) f ∧
      t≤sourceAtlasPrice T p.n N k s (a.indices 31) prec+169+2029*p.n*m^2 ∧ f.indices 31≤a.indices 31+26*(atlasWorkUnits T N (k*s))^2+targetStorageAdded p.n T m ∧
      (∀j,j∈[190520,190523] → f.indices j=a.indices j) ∧
      TailSpans side p.n m f ∧ (∀i:Fin p.n,squaredNormEstimate (headAndTail side m i.val f) (actualTargetNorm D (z i) (pick.rc i) (pick.lr i) side)) ∧
      f.indices 187500=m ∧ f.indices 187515=p.n ∧ MeasurementFrame a f ∧
      f.indices (targetCoefficientsPort (!side))=a.indices (targetCoefficientsPort (!side)) ∧ f.indices (targetGramPort (!side))=a.indices (targetGramPort (!side)):=by
  intro lv d N T s m prec qr control source
  obtain ⟨start,live,saved⟩:=source.spatial.query
  obtain ⟨go,stop,query,ram,re,ix⟩:=saved.open pc
  generalize stateEq:run (persistentGeometryCopies side true) a=b at go stop query ram re ix
  let c:MachineState:={b with pc:=0}
  obtain ⟨fm,top,otherC,otherG⟩:=saved_geometry_frame (f:=c) side ram re ix
  have wr:=control.move fm
  have sc:=source.move fm (ix _ (by cases side <;>decide))
  have geo:=query.move (f:=c) query.present (fun _ _=>rfl) (fun _ _=>rfl)
  obtain ⟨u,f,run,hf,bill,cap,dirs,sp,score,w,order,grow,keep,idx,bk,rho,constants⟩:=
    bounded_measured_side obs flag D z pick X W values near radB side Q R rfl wr.dimension wr.nodeSpan wr.nodes wr.maximum positive
      qr sc.low geo sc.spatial.windows wr.order wr.stride wr.bits wr.mesh wr.shift wr.radix sc.grid sc.span sc.heads
  have frame:=frame_of_measured_side side grow keep idx bk rho constants
  have ckeep:f.indices (targetCoefficientsPort (!side))=c.indices (targetCoefficientsPort (!side)):=idx _
    (by cases side <;>decide) (by cases side <;>decide)
  have gkeep:f.indices (targetGramPort (!side))=c.indices (targetGramPort (!side)):=idx _
    (by cases side <;>decide) (by cases side <;>decide)
  have dirframe:∀j∈[190520,190523],f.indices j=a.indices j:=by
    have no:∀j∈[190520,190523], j∉(persistentGeometryCopies side true).map destination:=by cases side <;>decide +kernel
    exact fun j h=>(dirs j h).trans (ix _ (no j h))
  let out:=relocateState (program (persistentGeometryCopies side true)).length f
  have merged:MeasurementFrame a f:=fm.trans frame
  have outFrame:MeasurementFrame a out:=by rcases merged with ⟨f0,f1,f2,f3,f4⟩;exact ⟨f0,f1,f2,f3,f4⟩
  refine ⟨_,out,execute_sequence _ _ _ _ _ _ _ go stop run,halted_sequence _ _ _ hf,?_,
    by change f.indices 31≤_;rw [top] at cap;exact cap,dirframe,by rcases sp with ⟨s0,s1,s2⟩;exact ⟨s0,s1,s2⟩,score,w,order,outFrame,ckeep.trans otherC,gkeep.trans otherG⟩
  change 9+1+u≤_
  change u≤sourceAtlasPrice T p.n N k s (c.indices 31) prec+159+2029*p.n*m^2 at bill
  rw [top] at bill;omega
end NLARootBatch.LocalTarget
end
