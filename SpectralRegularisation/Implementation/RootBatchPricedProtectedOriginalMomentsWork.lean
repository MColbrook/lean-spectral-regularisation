module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetBoundedCurrentMomentsWork
public import SpectralRegularisation.Implementation.RootBatchProtectedMomentsForRankWork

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

open NLARootBatch.ReferenceStarter NLARootBatch.LaneGuard NLARootBatch.Pairing
def paidRankMoments := protect currentSourceMeasurement savedMomentPorts
theorem protected_bounded_current_moments {p:Parameters}{r l j τ F G:ℕ}{A base:CMatrix p.n}{ref ready chosen a:MachineState}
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
    HeadMemory D z pick lv R d F G a → CallSource D z a → SpatialBankWords p.n d τ prec a →
    (∀side,ResidentSpatialSide side (sortedLowPole D lv side d) prec T (floor side)
      (a.indices (gramDirectoryPort side)) (extendR (R side)) a) →
    (∀side,IntegerGramBank p.n d prec (extendR (R side)) (a.indices (mantissaPort side)) a) →
    (∀side,a.indices (headPort side)+p.n≤a.indices 31) →
    (∀side (i:Fin p.n),a.memory (a.indices (leasedSlot side)+i.val)=selectedHeadValue D z pick lv R hd side i) →
    ∃(t:ℕ)(f:MachineState)(rank:Bool→ℕ),
      let M:=max (rank false) (rank true)
      execute paidRankMoments (t+7*savedMomentPorts.length) a=some f ∧ Halted paidRankMoments f ∧
      RealMomentSource D z pick (queryWidth T M s+1) f ∧ CallSource D z f ∧ HeadMemory D z pick lv R d F G f ∧
      (∀side,rank side≤min (p.n-d) (numeratorWidth side r l)) ∧
      t≤16000*(p.n+1)*(history+2)^2*(p.L+1)+1+
        measuredSourceClock T p.n (p.n-d) prec s (rank false) (rank true) (a.indices 31+400*(p.n+1)^2) ∧
      a.indices 31≤f.indices 31 ∧ f.indices 31≤a.indices 31+400*(p.n+1)^2+measuredSourceAllocation p.n (p.n-d) T s M ∧
      (∀y,y<a.indices 31 → f.memory y=a.memory y) ∧ ∀i∈savedMomentPorts, f.indices i=a.indices i ∧ f.registers i=a.registers i:=by
  intro lv d prec hd T s qr head call bank sides grid room heads
  obtain ⟨t,f,rank,go,halt,src,caps,rate,up,space,old⟩:=
    bounded_current_moments obs flag D z pick X W values near radB Q R floor history rn ln rc lc pc radius pairSpan pairs
      qr head bank sides grid room heads
  have reset:({a with pc:=0}:MachineState)=a:=by cases a;simpa using pc.symm
  have exe : execute currentSourceMeasurement t {a with pc:=0}=some f :=
    Eq.mpr (congrArg (fun i:MachineState=>execute currentSourceMeasurement t i=some f) reset) go
  obtain ⟨g,step,stop,trueSource,trueCall,trueHead,front,_,preserve,headers⟩ :=
    preserve_measured_rank_data (body:=currentSourceMeasurement) (a:=a) (f:=f) (t:=t) call head exe halt src up old pairSpan pairs radius
  have guardedStep : execute paidRankMoments (t+7*savedMomentPorts.length) a=some g :=
    Eq.mp (congrArg (fun i:MachineState=>execute paidRankMoments (t+7*savedMomentPorts.length) i=some g) reset) step
  exact ⟨t,g,rank,guardedStep,stop,trueSource,trueCall,trueHead,caps,rate,up.trans_eq front.symm,front.le.trans space,preserve,headers⟩
end NLARootBatch.LocalTarget
end
