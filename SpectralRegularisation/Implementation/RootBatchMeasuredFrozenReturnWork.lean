module

public import SpectralRegularisation.Implementation.RootBatchBothActualExitMatricesWork
public import SpectralRegularisation.Implementation.RootBatchCertifiedCappedResultMarkerWork
public import SpectralRegularisation.Implementation.RootBatchActualFrozenPotentialWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.Log.Correction
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Pairing NLARootBatch.ExactHead
  NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather NLARootBatch.ReferenceTransport NLARootIndividualReference
  NLARootLocalStagePotential NLAFFTClientCauchyDenseCanonicalData NLARootBatch.ActualTrial NLARootBatch.FactoredPerturbation
  NLARootBatch.Log.Pack NLARootBatch.MixedReference NLARootGeneralGenerator
open scoped Matrix.Norms.L2Operator
theorem measured_frozen_return {q w r l d F G j k:ℕ}{p:Parameters}{D:SourceData p.n r l}{z:Fin p.n→ℂ}{pick:Selected D z}{lv:Fin p.n→ℕ}{R:Bool→CMatrix p.n}
    (sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q){C:ℝ}(adopt:FastRetainedAdoption sch C)
    {A base:CMatrix p.n}{original:MachineState}(cp:IndividualCheckpoint p A base j original)(acc:accelerated p)
    (s:MachineState)(pc:s.pc=0){E:CMatrix p.n}{score:Fin p.n→ℝ}{flags:Finset (Fin p.n)}
    (data:ExitMatrices (p:=p) D z pick lv R d F G score flags E s)(stop:s.indices 114013≤s.indices 107700)
    (simple:Function.Injective D.eigenvals)(near:∀i,‖z i-D.μ i‖≤eta p*D.H⁻¹^(100*p.n))
    (start:Point p.n)(qcap:k≤paperK p.n)(same:start.E=physicalE p.n original)
    (first:frob (start.B-physicalB p.n original)≤eta p)(motion:‖D.B-start.B‖≤2*(k:ℝ)*p.radius)
    (nz:D.B.charpoly.discr≠0)(starter:(1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n original).charpoly.discr‖≤‖start.B.charpoly.discr‖)
    (gain:potential p start+(k:ℝ)*(paperM p.n p.depth:ℝ)/25≤potential p ⟨D.B,E⟩):
    let body:=sequenceProgram (NLANaturalIndexCode.program (arrange 193006)) (frozenCorrection sch)
    ∃ t f, execute (sequenceProgram body markFrozen) (13+1+t+1+1) s=some f ∧ Halted (sequenceProgram body markFrozen) f ∧
      (t:ℝ)≤40+(18*p.n*p.n:ℕ)+C*(adoptionEnvelope p.n (max r l)+cofactorWeight p.n (max r l)) ∧
      FrozenPayload p A f ∧ f.indices 114016=3 ∧ stateEnergy p original+(k:ℝ)*(paperM p.n p.depth:ℝ)/25-1/2≤stateEnergy p f:=by
  intro body
  have budget:=accepted_correction_budget cp acc qcap start.B D.B first motion
  have a:=data.actual.live
  have b:=data.nominal.live
  obtain ⟨t,f,ex,hf,cost,packet,proxy,sm,disc⟩:=correct_stored_capped_count sch hq adopt s pc data.head data.call data.scores stop simple data.actual.words
    (by simpa only [Nat.mul_assoc] using a) (by simpa only [Nat.mul_assoc] using b) data.delta (eta p) (eta_positive p).le (NLARootAdoptionGeometryBridge.eta_le_one p) near budget
  have result:CappedResult A D.B E (eta p) f:=⟨packet,proxy.trans data.nominal.words,sm,disc⟩
  obtain ⟨g,eg,hg,tag,out⟩:=suffix_capped_result (body:=body) ex hf result
  exact ⟨t,g,eg,hg,cost,out.frozen,tag,(capped_result_gains cp acc start ⟨D.B,E⟩ same nz starter gain out).1⟩
end NLARootBatch.Log.Correction
end
