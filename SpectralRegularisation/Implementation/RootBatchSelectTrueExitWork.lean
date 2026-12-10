module

public import SpectralRegularisation.Implementation.RootBatchMeasuredFrozenReturnWork
public import SpectralRegularisation.Implementation.RootBatchFullRankReturnFromMatricesWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalExitDispatchWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.Log.Correction
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Pairing NLARootBatch.ExactHead
  NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather NLARootBatch.ReferenceTransport NLARootIndividualReference
  NLARootLocalStagePotential NLAFFTClientCauchyDenseCanonicalData NLARootBatch.ActualTrial NLARootBatch.FactoredPerturbation
  NLARootBatch.Log.Pack NLARootBatch.MixedReference NLARootGeneralGenerator NLARootBatch.PricedIteration NLARootTerminalCompact
open scoped Matrix.Norms.L2Operator
def frozenFromMatrices {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w):Program:=sequenceProgram (sequenceProgram (NLANaturalIndexCode.program (arrange 193006)) (frozenCorrection sch)) markFrozen
def fullFromMatrices {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w):Program:=sequenceProgram (installAndControl sch) restartCompact
def chooseExit {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w):Program:=ExitDispatch.branchProgram (frozenFromMatrices sch) (fullFromMatrices sch)
def exitOutcome (p:Parameters)(A base:CMatrix p.n)(j k:ℕ)(original f:MachineState):Prop:=
  (k=paperK p.n ∧ IndividualCheckpoint p A base (j+k+2) f ∧ NLARootTerminalCompact.Layout p.n f ∧
    stateEnergy p original+(k:ℝ)*(paperM p.n p.depth:ℝ)/50≤stateEnergy p f) ∨
  (k<paperK p.n ∧ FrozenPayload p A f ∧ f.indices 114016=3 ∧ stateEnergy p original+(k:ℝ)*(paperM p.n p.depth:ℝ)/25-1/2≤stateEnergy p f)
theorem chosen_return_from_matrices {q w r l d F G j k:ℕ}{p:Parameters}{D:SourceData p.n r l}{z:Fin p.n→ℂ}{pick:Selected D z}{lv:Fin p.n→ℕ}{R:Bool→CMatrix p.n}
    (sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q){C:ℝ}(adopt:FastRetainedAdoption sch C)
    {A base:CMatrix p.n}{original:MachineState}(cp:IndividualCheckpoint p A base j original)(acc:accelerated p)
    (s:MachineState)(pc:s.pc=0){E:CMatrix p.n}{score:Fin p.n→ℝ}{flags:Finset (Fin p.n)}
    (data:ExitMatrices (p:=p) D z pick lv R d F G score flags E s)
    (simple:Function.Injective D.eigenvals)(scale:D.H=H p)(near:∀i,‖z i-D.μ i‖≤eta p*D.H⁻¹^(100*p.n))
    (start:Point p.n)(rank:s.indices 130802=k)(upper:s.indices 107710=paperK p.n)(capped:k<paperK p.n → s.indices 114013≤s.indices 107700)(qcap:k≤paperK p.n)(same:start.E=physicalE p.n original)
    (first:frob (start.B-physicalB p.n original)≤eta p)(inside:frob ((D.B-start.B)-(E-start.E))≤(k:ℝ)*eta p)(motion:‖D.B-start.B‖≤2*(k:ℝ)*p.radius)
    (nz:D.B.charpoly.discr≠0)(starter:(1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n original).charpoly.discr‖≤‖start.B.charpoly.discr‖)
    (gain:potential p start+(k:ℝ)*(paperM p.n p.depth:ℝ)/25≤potential p ⟨D.B,E⟩):
    ∃ t f,execute (chooseExit sch) t s=some f ∧ Halted (chooseExit sch) f ∧ exitOutcome p A base j k original f ∧
      (t:ℝ)≤100+(18*p.n*p.n:ℕ)+C*(adoptionEnvelope p.n (max r l)+cofactorWeight p.n (max r l))+
        (if k<paperK p.n then 0 else (3000400*(p.n+1)^2*p.L:ℕ):ℝ):=by
  have reset:{s with pc:=0}=s:=by cases s;simp_all
  by_cases before:k<paperK p.n
  · obtain ⟨u,f,ex,hf,time,frozen,tag,work⟩:=measured_frozen_return sch hq adopt cp acc s pc data (capped before) simple near start qcap same first motion nz starter gain
    have read:s.indices 130802<s.indices 107710:=by rwa [rank,upper]
    obtain ⟨go,stop⟩:=ExitDispatch.branch_high (frozenFromMatrices sch) (fullFromMatrices sch) s f _ pc read (reset.symm ▸ ex) hf
    refine ⟨_,_,go,stop,Or.inr ⟨before,preserve_frozen_pc frozen _,tag,work⟩,?_⟩
    rw [if_pos before];push_cast at *;linarith only [time]
  · have endk:k=paperK p.n:=by omega
    have k1:1≤paperK p.n:=NLARootPhaseParameters.phaseK_positive _
    obtain ⟨u,v,f,ex,hf,time,work,next,lay,gain'⟩:=full_batch_return_from_matrices sch hq adopt cp acc s pc data simple scale near
      start (by omega) qcap same first inside motion nz starter gain
    have read:s.indices 107710≤s.indices 130802:=by rw [rank,upper,endk]
    obtain ⟨go,stop⟩:=ExitDispatch.branch_low (frozenFromMatrices sch) (fullFromMatrices sch) s f _ pc read (reset.symm ▸ ex) hf
    have kept:=keep_checkpoint_pc next lay ((ExitDispatch.branchPrefix (frozenFromMatrices sch)).length+f.pc)
    refine ⟨_,_,go,stop,Or.inl ⟨endk,kept.1,kept.2,gain'⟩,?_⟩
    rw [if_neg before];have w':(v:ℝ)≤(3000400*(p.n+1)^2*p.L:ℕ):=by exact_mod_cast work
    push_cast at time w' ⊢;linarith only [time,w']
end NLARootBatch.Log.Correction
end
