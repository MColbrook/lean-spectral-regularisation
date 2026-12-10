module

public import SpectralRegularisation.Implementation.RootBatchQRSignRunBothQuerySidesWork
public import SpectralRegularisation.Implementation.RootBatchQRSignAddressesToInputsWork
public import SpectralRegularisation.Implementation.RootBatchQRSignObservedDirectionErrorsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 17000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Gather NLARootBatch.Log NLARootIndividualReference
  NLARootLocalStagePotential NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
def signReconstructTerm:=sequenceProgram signAddresses signQueryReferencePair

theorem term_from_physical_gain_signs {p : Parameters} {A B : CMatrix p.n} {r : ℕ} {ref ready selected : MachineState}
    (obs : RoundObservation p A B r ref ready selected) (flag : selected.indices 114016=2) (D E : CMatrix p.n) (m : ℕ)
    (a : MachineState) (pc : a.pc=0) (frozen : ℕ) :
    let level:=fun k : Fin p.n=>recordLevel p.L (weight ready k)
    let raw:=rawBase m p.n (a.indices 177002)
    let nom:=nomBase m p.n (a.indices 177002)
    OriginalReferenceCaches a level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen →
    a.indices 177003=p.n → a.indices 177004=m → GainBank p D E m a raw nom →
    ∃ t f,execute signReconstructTerm t a=some f ∧ Halted signReconstructTerm f ∧ t≤248000*p.n*p.L+37 ∧
      f.indices 130803=a.indices 31+nom true+p.n ∧ f.indices 130804=f.indices 130803+2*p.n ∧ f.indices 31=f.indices 130803+4*p.n ∧
      f.indices 130805=nom false ∧ f.indices 130806=nom true ∧ f.indices 179063=raw true ∧
      (∀ side:Bool,∀ j:Fin p.n,f.memory (f.indices (queryNomPort side)+j.val)=a.memory (nom side+j.val)) ∧
      (∀ j<p.n,f.memory (f.indices 179063+j)=a.memory (raw true+j)) ∧
      InputSpan p.n (f.indices 31) f ∧
      ‖nominalLeft (inputTerm p.n f)-termLeft (physicalX p.n ref) (inputTerm p.n f)‖≤signEps p.n p.L ∧
      ‖nominalRight (inputTerm p.n f)-termRight (physicalW p.n ref) (inputTerm p.n f)‖≤signEps p.n p.L ∧
      ‖termLeft (physicalX p.n ref) (inputTerm p.n f)‖≤1 ∧ ‖nominalRight (inputTerm p.n f)‖≤1/2 ∧
      ∀ x,x<a.indices 31 → f.memory x=a.memory x:=by
  intro level raw nom cache n mword gain
  obtain ⟨go,hg,_,right,n0,n1,ct,mem,_,_⟩:=sign_addresses a pc m p.n mword n
  let c:={signAddressed a with pc:=0}
  have npos : 0<p.n:=by have:=p.order;omega
  obtain ⟨prepared,nominal⟩:=address_prepares_observed_signs pc cache n mword npos
  obtain ⟨u,f,ex,hh,ut,fr,pt,pt2,words,old,ports⟩:=execute_signed_pair obs flag c rfl frozen a raw nom gain.signs prepared
  have cp : c.indices 31=a.indices 31+nom true+p.n:=ct
  have nu : f.indices 130805=nom false:=(ports 130805 (by decide)).trans n0
  have nv : f.indices 130806=nom true:=(ports 130806 (by decide)).trans n1
  have rw0 : f.indices 179063=raw true:=(ports 179063 (by decide)).trans right
  have prev : c.memory=a.memory:=mem
  have nword (side:Bool) (j:Fin p.n): f.memory (f.indices (queryNomPort side)+j.val)=a.memory (nom side+j.val):=by
    have same : f.indices (queryNomPort side)=c.indices (queryNomPort side):=ports _ (by cases side <;> decide)
    rw [same];obtain ⟨value,live⟩:=nominal side j.val j.isLt;exact (old _ live).trans value
  have left := nword false;have rightNom := nword true
  have good:=observed_query_direction_errors obs flag f a raw nom gain.signs left rightNom words
  have sizes:=actual_gain_term_sizes f a raw nom gain left rightNom (physicalX p.n ref) good.1
  have nl : nom false≤nom true:=by simp [nom,nomBase] <;> omega
  have rr : raw true≤nom true:=by simp [raw,nom,rawBase,nomBase,twoPassRightBase,scaledOutputBase] <;> omega
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg ex,halted_sequence _ _ _ hh,by omega,pt.trans cp,pt2.trans (congrArg (fun x=>x+2*p.n) pt.symm),
    fr.trans (congrArg (fun x=>x+4*p.n) pt.symm),nu,nv,rw0,nword,?_,?_,good.1,good.2,sizes.1,sizes.2,?_⟩
  · intro j hj;change f.memory (f.indices 179063+j)=_;rw [rw0];apply (old _ _).trans (congrFun prev _);rw [cp];omega
  · constructor
    · change f.indices 130803+2*p.n≤f.indices 31;rw [pt,fr];omega
    · change f.indices 130804+2*p.n≤f.indices 31;rw [pt2,fr];omega
    · change f.indices 130805+p.n≤f.indices 31;rw [nu,fr,cp];omega
    · change f.indices 130806+p.n≤f.indices 31;rw [nv,fr,cp];omega
  · intro x hx;exact (old x (by rw [cp];omega)).trans (congrFun prev x)
end NLARootBatch.Packed
end
