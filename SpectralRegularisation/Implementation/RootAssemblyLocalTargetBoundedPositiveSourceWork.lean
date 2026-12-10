module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetBoundedResidentPassWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetMoveMomentSourceWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetThreeHaltedRunsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetStoredTailFrameWork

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
def boundedPositiveTargetMoments:=sequenceProgram (boundedResidentTargetPass false) (sequenceProgram (boundedResidentTargetPass true) embedMoments)
theorem bounded_positive_target_moments {p:Parameters}{r l j τ M:ℕ}{A base:CMatrix p.n}{ref ready chosen a:MachineState}
    (obs:RoundObservation p A base j ref ready chosen)(flag:chosen.indices 114016=2)
    (D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)(X:D.X₀=physicalX p.n ref)(W:D.W₀=physicalW p.n ref)
    (values:D.eigenvals=physicalValues p.n ref)(near:∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))(radB:‖D.B‖≤3/2)
    (Q R:Bool→CMatrix p.n)(rank floor:Bool→ℕ)(origin:Bool→MachineState)(pc:a.pc=0)(positive:1≤M):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let d:=highCount (orderedLevel lv) τ
    let N:=p.n-d
    let T:=τ+14
    let s:=taylorDepth τ p.n
    let m:=queryWidth T M s
    let prec:=momentPrecision τ p.n
    (∀side,QRPrefix le_rfl (fun i=>observedSource side (physicalX p.n ref) (physicalW p.n ref) (sortedPermutation lv i))
      (fun i=>2^orderedLevel lv i) (Q side) (R side)) → MomentInputWords D z pick d τ M a →
    (∀side,ResidentSideInput D z pick lv side d (rank side) τ (floor side) (high_count_le (orderedLevel lv) τ) R (origin side) a) →
    ∃u v e right left out,execute boundedPositiveTargetMoments (u+1+(v+1+e)) a=some out ∧ Halted boundedPositiveTargetMoments out ∧
      RealMomentSource D z pick (m+1) out ∧
      execute (boundedResidentTargetPass false) u a=some right ∧ Halted (boundedResidentTargetPass false) right ∧
      execute (boundedResidentTargetPass true) v {right with pc:=0}=some left ∧ Halted (boundedResidentTargetPass true) left ∧
      u≤sourceAtlasPrice T p.n N (rank false) s (a.indices 31) prec+169+2029*p.n*m^2 ∧
      v≤sourceAtlasPrice T p.n N (rank true) s (right.indices 31) prec+169+2029*p.n*m^2 ∧ e≤2*configuredPrice p.n m+52 ∧
      right.indices 31≤a.indices 31+26*(atlasWorkUnits T N ((rank false)*s))^2+targetStorageAdded p.n T m ∧
      left.indices 31≤right.indices 31+26*(atlasWorkUnits T N ((rank true)*s))^2+targetStorageAdded p.n T m ∧
      a.indices 31≤out.indices 31 ∧ out.indices 31=expandedEnd (expandedEnd (left.indices 31) p.n m) p.n m ∧
      (∀y,y<a.indices 31 → out.memory y=a.memory y):=by
  intro lv d N T s m prec qr control input
  obtain ⟨u,b,runR,stopR,costR,spaceR,dirsR,sR,valR,wr,nr,frameR,_,_⟩:=
    bounded_resident_targets obs flag D z pick X W values near radB false (Q false) R pc positive (qr false) control (input false)
  let c:MachineState:={b with pc:=0}
  have fc:MeasurementFrame a c:=by rcases frameR with ⟨f0,f1,f2,f3,f4⟩;exact ⟨f0,f1,f2,f3,f4⟩
  have nextControl:=control.move fc
  have nextSide:ResidentSideInput D z pick lv true d (rank true) τ (floor true) (high_count_le (orderedLevel lv) τ) R (origin true) c:=(input true).move fc (dirsR _ (by decide))
  obtain ⟨v,f,runL,stopL,costL,spaceL,_,sL,valL,wf,nf,frameL,co,gr⟩:=
    bounded_resident_targets obs flag D z pick X W values near radB true (Q true) R rfl positive (qr true) nextControl nextSide
  have fh:MeasurementFrame b f:=by rcases frameL with ⟨f0,f1,f2,f3,f4⟩;exact ⟨f0,f1,f2,f3,f4⟩
  have combined:=frameR.trans fh
  have head:f.indices 187480=b.indices 187480:=fh.source _ (by decide)
  obtain ⟨rs,score⟩:=stored_tail_after false sR fh.growth fh.memory co gr head
  let g:MachineState:={f with pc:=0}
  have finalInputs:MomentInputWords D z pick d τ M g:=control.move (by rcases combined with ⟨i0,i1,i2,i3,i4⟩;exact ⟨i0,i1,i2,i3,i4⟩)
  obtain ⟨e,last,ex,done,bill,realSource,top,preWords,_,_⟩:=embed_real_moments D z pick g rfl nf wf finalInputs.radius
    (by rcases rs with ⟨x0,x1,x2⟩;exact ⟨x0,x1,x2⟩) (by rcases sL with ⟨x0,x1,x2⟩;exact ⟨x0,x1,x2⟩)
    finalInputs.nodeSpan finalInputs.pairSpan finalInputs.nodes finalInputs.pairs
    (fun i=>by change squaredNormEstimate (headAndTail false m i.val f) _;rw [score i];exact valR i) valL
  have lastGrowth:g.indices 31≤last.indices 31:=by rw [top];unfold expandedEnd expandedGBase;omega
  obtain ⟨out,joined,doneO,mem,ix,re⟩:=three_halted_runs
    (x:=boundedResidentTargetPass false) (y:=boundedResidentTargetPass true) (z:=embedMoments)
    (a:=a) (b:=b) (c:=f) (d:=last) runR stopR runL stopL ex done
  have measured:RealMomentSource D z pick (m+1) out:=moment_source_same_storage realSource mem ix re
  have lastTop:out.indices 31=last.indices 31:=congrFun ix 31
  refine ⟨u,v,e,b,f,out,joined,doneO,measured,runR,stopR,runL,stopL,costR,costL,bill,
    spaceR,spaceL,(combined.growth.trans lastGrowth).trans_eq lastTop.symm,lastTop.trans top,?_⟩
  intro y small;exact (congrFun mem y).trans ((preWords y (small.trans_le combined.growth)).trans (combined.memory y small))
end NLARootBatch.LocalTarget
end
