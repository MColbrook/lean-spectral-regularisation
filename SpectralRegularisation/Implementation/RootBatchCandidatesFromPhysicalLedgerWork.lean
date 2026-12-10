module

public import SpectralRegularisation.Implementation.RootBatchCandidateFromAcceptedHistoryWork
public import SpectralRegularisation.Implementation.RootBatchAcceptedHistoryLedgerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log NLAFFTClientReferenceCauchyPencilCharpolyValues NLARootLocalStagePotential NLAResolventTrueVectors NLARootIndividualReference NLARootBatch.Pairing NLARootBatch.Gather NLARootGeneralCandidate NLARootBatch.ReferenceTransport NLARootBatch.FactoredPerturbation NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator
theorem actual_candidates_from_ledger {p:Parameters}{A base:CMatrix p.n}{j k bank:ℕ}{ref ready sel:MachineState}
    (obs:RoundObservation p A base j ref ready sel)(flag:sel.indices 114016=2)(a:MachineState)(pc:a.pc=0)
    (h:LoggedReference p k bank (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) a){initial:MachineState}(cp:IndividualCheckpoint p A base j initial)(fast:accelerated p)
    (start:Point p.n)(E:CMatrix p.n)(within:k≤paperK p.n)(same:start.E=physicalE p.n initial)(first:frob (start.B-physicalB p.n initial)≤eta p)
    (keep:(1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n initial).charpoly.discr‖≤‖start.B.charpoly.discr‖):
    let M:=logMatrix (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) k bank a.memory
    AcceptedLedger p start ⟨M,E⟩ k (physicalValues p.n ref) →
    ∃(t r l:ℕ)(f prep entry:MachineState)(D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)(allocated:recordBase p.n bank (k+1)≤prep.indices 31),
      let arena:=arenaOf _ _ _ _ allocated
      execute actualRecordedCandidates t a=some f ∧ Halted actualRecordedCandidates f ∧
      (t:ℝ)≤(10000*(p.n+1)*(k+2)^2+16:ℕ)+(18+1+(factorsClock arena+11)+3+12:ℕ)+NLARootAdoptionRoot.timeBudget {entry with pc:=0}+
        (fastCofactorClock p.n r l (arena.R+2*p.n*(k+1)+146*(p.n+1)):ℝ)+5 ∧
      0<r ∧ r≤k+1 ∧ 0<l ∧ l≤k+1 ∧ D.B=M ∧ D.X₀=physicalX p.n ref ∧ D.W₀=physicalW p.n ref ∧
      D.eigenvals=physicalValues p.n ref ∧ D.H=H p ∧ CallSource D z f ∧ AbsoluteAdjugateSources D z pick f ∧
      a.indices 31≤f.indices 31 ∧ (∀x,x<a.indices 31 → f.memory x=a.memory x) ∧
      Function.Injective z ∧ (∀i,‖z i-D.μ i‖≤eta p*(D.H⁻¹)^(100*p.n)) ∧ (∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) ∧ ∀i j,z i≠D.eigenvals j:=by
  intro M ledger
  obtain ⟨norm,disc,_,_,short,fuel⟩:=ledger.query_window cp fast within same first keep
  have ok:‖M‖≤2:=by change ‖M‖≤3/2 at norm;linarith only [norm]
  exact candidates_from_accepted_history obs flag a pc h short fuel ok disc ledger.floor
end NLARootBatch.Log.Pack
end
