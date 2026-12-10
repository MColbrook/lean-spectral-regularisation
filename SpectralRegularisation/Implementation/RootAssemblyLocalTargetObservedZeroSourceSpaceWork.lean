module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetZeroSourceSpaceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceEmptyRankHeadEstimateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 23000
namespace NLARootBatch.LocalTarget
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Packed
  NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision NLARootBatch.PrecisionGroups NLARootMixedQR
  NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector NLARootBatch.ExactHead
  NLARootBatch.MomentConstruction NLAResolventVectorAccuracy NLARootBatch.MomentEmbed NLARootBatch.MomentGeometry
  NLALocalIterationMixedMomentContraction NLALocalIterationMixedMomentExecutionData NLARootBatch.Gather
open scoped Matrix.Norms.L2Operator
theorem observed_zero_rank_moments_with_space {p:Parameters}{r l d j:ℕ}{A base:CMatrix p.n}{ref ready chosen:MachineState}
    (obs:RoundObservation p A base j ref ready chosen)(flag:chosen.indices 114016=2)
    (D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)(X:D.X₀=physicalX p.n ref)(W:D.W₀=physicalW p.n ref)
    (Q R:Bool→CMatrix p.n)(hd:d≤p.n)(near:∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))
    (origin bank:Bool→MachineState)(a:MachineState)(pc:a.pc=0)(dim:a.indices 180000=p.n)
    (right:a.indices 187430=0)(left:a.indices 187440=0)(head:∀side,a.indices (headPort side)+p.n≤a.indices 31)
    (radius:0<a.registers 106180)(nodes:a.indices 113707+2*p.n≤a.indices 31)(pair:a.indices 140017+2*p.n≤a.indices 31)
    (zn:∀i:Fin p.n,memWord a.memory (a.indices 113707) i.val=z i)
    (pi:∀i:Fin p.n,memWord a.memory (a.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i)):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    (∀side,QRPrefix le_rfl (fun i=>observedSource side (physicalX p.n ref) (physicalW p.n ref) (sortedPermutation lv i))
      (fun i=>2^orderedLevel lv i) (Q side) (R side)) →
    (∀side,LowStoredAt D lv side d z pick 0 (origin side) (bank side)) →
    (∀side (i:Fin p.n),a.memory (a.indices (headPort side)+i.val)=selectedHeadValue D z pick lv R hd side i) →
    ∃t f,execute zeroRankMoments t a=some f ∧ Halted zeroRankMoments f ∧
      t≤32*p.n+2*configuredPrice p.n 1+85 ∧ RealMomentSource D z pick 2 f ∧ f.indices 31=expandedEnd (expandedEnd (a.indices 31+8*p.n) p.n 1) p.n 1 ∧
      (∀x,x<a.indices 31 → f.memory x=a.memory x):=by
  intro lv qr low heads
  have estimate(side:Bool)(t:Fin p.n):squaredNormEstimate (a.memory (a.indices (headPort side)+t.val))
      (actualTargetNorm D (z t) (pick.rc t) (pick.lr t) side):=by
    rw [heads]
    exact empty_rank_selected_head obs flag D z pick X W side (Q side) R hd t (bank side) (near t) (qr side) (low side)
  exact zero_rank_moments_with_space D z pick a pc dim right left head radius nodes pair zn pi (estimate false) (estimate true)
end NLARootBatch.LocalTarget
end
