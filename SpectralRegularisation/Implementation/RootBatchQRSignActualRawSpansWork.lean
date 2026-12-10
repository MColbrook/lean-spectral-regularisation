module

public import SpectralRegularisation.Implementation.RootBatchQRSignPhaseWordsFromGainWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 15500
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Gather NLARootBatch.Log NLARootIndividualReference
  NLARootLocalStagePotential NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups
theorem phase_sign_pointer_spans {p : Parameters} {A B : CMatrix p.n} {r : ℕ} {ref ready selected : MachineState}
    (obs : RoundObservation p A B r ref ready selected) (flag : selected.indices 114016=2) (D E : CMatrix p.n) (m : ℕ)
    (a f : MachineState) (pc : a.pc=0) (frozen t : ℕ) :
    let level:=fun k : Fin p.n=>recordLevel p.L (weight ready k)
    let raw:=rawBase m p.n (a.indices 177002)
    let nom:=nomBase m p.n (a.indices 177002)
    OriginalReferenceCaches a level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen →
    a.indices 177003=p.n → a.indices 177004=m → GainBank p D E m a raw nom →
    execute phaseSignCoordinates t a=some f → Halted phaseSignCoordinates f →
    f.indices 131166=raw true ∧ f.indices 131167=nom true ∧ f.indices 131166+p.n≤f.indices 31 ∧ f.indices 131167<f.indices 31:=by
  intro level raw nom cache dim cnt bank actual halted
  obtain ⟨u,h,go,hg,_,pa,_,endptr,_,n1,r1,_⟩:=term_from_physical_gain_signs obs flag D E m a pc frozen cache dim cnt bank
  let c:={h with pc:=0}
  obtain ⟨run,hh,rr,nn,_,_,ix⟩:=route_signed_query_to_phase c rfl
  let out:=relocateState signReconstructTerm.length (signPhaseReady c)
  have execution : execute phaseSignCoordinates (u+1+3) a=some out:=execute_sequence _ _ _ _ _ _ _ go hg run
  have stop : Halted phaseSignCoordinates out:=halted_sequence _ _ _ hh
  obtain ⟨_,eq⟩:=execute_halted_trace_unique _ _ _ _ _ _ actual execution halted stop
  subst f
  have pv : out.indices 131166=raw true:=rr.trans r1
  have nv : out.indices 131167=nom true:=nn.trans n1
  have cap : out.indices 31=h.indices 130803+4*p.n:=(ix 31 (by decide) (by decide) (by decide)).trans endptr
  have source : h.indices 130803=a.indices 31+nom true+p.n:=pa
  have lim : raw true≤nom true:=by simp [nom,raw,nomBase,rawBase,scaledOutputBase,twoPassRightBase] <;> omega
  have pos:=p.order
  exact ⟨pv,nv,by rw [pv,cap,source];omega,by rw [nv,cap,source];omega⟩
end NLARootBatch.Packed
end
