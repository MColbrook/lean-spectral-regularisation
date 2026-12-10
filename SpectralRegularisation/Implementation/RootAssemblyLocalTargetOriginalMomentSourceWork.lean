module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetBoundedPositiveSourceWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetObservedZeroSourceSpaceWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetWidthHeaderFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetMoveMomentSourceWork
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
def measuredOriginalMoments:=rankDispatch boundedPositiveTargetMoments zeroRankMoments

def localMeasurementBound (T n N prec s M r l initial final clock:ℕ):Prop:=
  let m:=queryWidth T M s
  (M=0 ∧ clock≤32*n+2*configuredPrice n 1+100 ∧ final=expandedEnd (expandedEnd (initial+8*n) n 1) n 1) ∨
  (1≤M ∧ ∃right left, right ≤ initial+26*(atlasWorkUnits T N (r*s))^2+targetStorageAdded n T m ∧
     left≤right+26*(atlasWorkUnits T N (l*s))^2+targetStorageAdded n T m ∧
     final=expandedEnd (expandedEnd left n m) n m ∧
     clock≤sourceAtlasPrice T n N r s initial prec+sourceAtlasPrice T n N l s right prec+
       4058*n*m^2+2*configuredPrice n m+407)

theorem measured_original_moments {p:Parameters}{r l j τ M:ℕ}{A base:CMatrix p.n}{ref ready chosen a:MachineState}
    (obs:RoundObservation p A base j ref ready chosen)(flag:chosen.indices 114016=2)
    (D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)(X:D.X₀=physicalX p.n ref)(W:D.W₀=physicalW p.n ref)
    (values:D.eigenvals=physicalValues p.n ref)(near:∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))(radB:‖D.B‖≤3/2)
    (Q R:Bool→CMatrix p.n)(rank floor:Bool→ℕ)(origin:Bool→MachineState)(pc:a.pc=0):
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
    ∃t f,execute measuredOriginalMoments t a=some f ∧ Halted measuredOriginalMoments f ∧ RealMomentSource D z pick (m+1) f ∧
      a.indices 31≤f.indices 31 ∧ (∀y,y<a.indices 31 → f.memory y=a.memory y) ∧
      localMeasurementBound T p.n N prec s M (rank false) (rank true) (a.indices 31) (f.indices 31) t:=by
  intro lv d N T s m prec qr control inputs
  let c:MachineState:={run widthArgs a with pc:=0}
  obtain ⟨header,front,words,dirs⟩:=width_header_frame a
  change MeasurementFrame a c at header
  have cfg:=control.move header
  have after(side:Bool):ResidentSideInput D z pick lv side d (rank side) τ (floor side) (high_count_le (orderedLevel lv) τ) R (origin side) c:=
    (inputs side).move header (dirs side)
  change c.indices 31=a.indices 31 at front
  change c.memory=a.memory at words
  by_cases positive:0<M
  · obtain ⟨u,v,e,b,h,f,run,hf,src,_,_,_,_,first,second,embed,right,left,up,final,old⟩:=
      bounded_positive_target_moments obs flag D z pick X W values near radB Q R rank floor origin rfl positive qr cfg after
    have test:0<max (a.indices 187430) (a.indices 187440):=by rw [control.maximum];exact positive
    obtain ⟨t,out,op,done,bill,ram,ix,re⟩:=rank_dispatch boundedPositiveTargetMoments zeroRankMoments a pc (u+1+(v+1+e)) f
      (by simpa only [ite_eq_left test] using run) (by simpa only [ite_eq_left test] using hf)
    have top:out.indices 31=f.indices 31:=congrFun ix 31
    refine ⟨t,out,op,done,moment_source_same_storage src ram ix re,by rw [top,←front];exact up,?_,Or.inr ⟨positive,b.indices 31,h.indices 31,?_,left,top.trans final,?_⟩⟩
    · intro y small;rw [ram];exact (old y (by rw [front];exact small)).trans (congrFun words y)
    · simpa only [front] using right
    · rw [front] at first
      change t≤sourceAtlasPrice T p.n N (rank false) s (a.indices 31) prec+sourceAtlasPrice T p.n N (rank true) s (b.indices 31) prec+
        4058*p.n*m^2+2*configuredPrice p.n m+407
      have twice:4058*p.n*m^2=2029*p.n*m^2+2029*p.n*m^2:=by ring
      change u≤sourceAtlasPrice T p.n N (rank false) s (a.indices 31) prec+169+2029*p.n*m^2 at first
      change v≤sourceAtlasPrice T p.n N (rank true) s (b.indices 31) prec+169+2029*p.n*m^2 at second
      change e≤2*configuredPrice p.n m+52 at embed
      rw [twice];omega
  · have zero:M=0:=by omega
    have raw:max (c.indices 187430) (c.indices 187440)=0:=cfg.maximum.trans zero
    have hr:c.indices 187430=0:=by omega
    have hl:c.indices 187440=0:=by omega
    have empty(side:Bool):rank side=0:=by
      have eq: c.indices (lowSlotBase side)=rank side:=(after side).low.read.1
      cases side <;>simp [lowSlotBase,hr,hl] at eq <;>omega
    have low(side:Bool):LowStoredAt D lv side d z pick 0 (origin side) c:=by simpa only [empty side] using (after side).low
    have hword(side:Bool)(i:Fin p.n):c.memory (c.indices (headPort side)+i.val)=selectedHeadValue D z pick lv R (high_count_le (orderedLevel lv) τ) side i:=by
      have same:headPort side=leasedSlot side:=by cases side <;>rfl
      rw [same];exact (after side).heads i
    obtain ⟨u,f,run,hf,fee,src,final,old⟩:=observed_zero_rank_moments_with_space obs flag D z pick X W Q R (high_count_le (orderedLevel lv) τ)
      near origin (fun _=>c) c rfl cfg.dimension hr hl (fun side=>(after side).span)
      cfg.radius cfg.nodeSpan cfg.pairSpan cfg.nodes cfg.pairs qr low hword
    have test:¬0<max (a.indices 187430) (a.indices 187440):=by rw [control.maximum,zero];omega
    obtain ⟨t,out,op,done,bill,ram,ix,re⟩:=rank_dispatch boundedPositiveTargetMoments zeroRankMoments a pc u f
      (by simpa only [ite_eq_right test] using run) (by simpa only [ite_eq_right test] using hf)
    have one:m=1:=by simp [m,queryWidth,zero]
    have top:out.indices 31=f.indices 31:=congrFun ix 31
    rw [front] at final
    refine ⟨t,out,op,done,?_,?_,?_,Or.inl ⟨zero,by omega,top.trans final⟩⟩
    · rw [one];exact moment_source_same_storage src ram ix re
    · rw [top,final];unfold expandedEnd expandedGBase;omega
    · intro y small;rw [ram];exact (old y (by rw [front];exact small)).trans (congrFun words y)
end NLARootBatch.LocalTarget
end
