module

public import SpectralRegularisation.Implementation.RootBatchQRSignTermFromGainWork
public import SpectralRegularisation.Implementation.RootBatchQRSignRoutePhaseInputsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 17000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Gather NLARootBatch.Log NLARootIndividualReference
  NLARootLocalStagePotential NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups
def phaseSignCoordinates:=sequenceProgram signReconstructTerm signPhaseRoute
structure SignPhaseWords (p : Parameters) (X W : CMatrix p.n) (f s : MachineState) (raw nom : Bool→ℕ) : Prop where
  raw_v : ∀ j<p.n,f.memory (f.indices 131166+j)=s.memory (raw true+j)
  scale_v : f.memory (f.indices 131167)=s.memory (nom true)
  u : ∀ i:Fin p.n,f.memory (f.indices 130805+i.val)=s.memory (nom false+i.val)
  v : ∀ i:Fin p.n,f.memory (f.indices 130806+i.val)=s.memory (nom true+i.val)
  span : InputSpan p.n (f.indices 31) f
  left_error : ‖nominalLeft (inputTerm p.n f)-termLeft X (inputTerm p.n f)‖≤signEps p.n p.L
  right_error : ‖nominalRight (inputTerm p.n f)-termRight W (inputTerm p.n f)‖≤signEps p.n p.L
  left_size : ‖termLeft X (inputTerm p.n f)‖≤1
  right_size : ‖nominalRight (inputTerm p.n f)‖≤1/2
  apart : ∀ T,T+6*p.n+2≤s.indices 177002 → SourcesAway p.n T f

theorem phase_words_from_gain {p : Parameters} {A B : CMatrix p.n} {r : ℕ} {ref ready selected : MachineState}
    (obs : RoundObservation p A B r ref ready selected) (flag : selected.indices 114016=2) (D E : CMatrix p.n) (m : ℕ)
    (a : MachineState) (pc : a.pc=0) (frozen : ℕ) :
    let level:=fun k : Fin p.n=>recordLevel p.L (weight ready k)
    let raw:=rawBase m p.n (a.indices 177002)
    let nom:=nomBase m p.n (a.indices 177002)
    OriginalReferenceCaches a level (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) frozen →
    a.indices 177003=p.n → a.indices 177004=m → GainBank p D E m a raw nom →
    ∃ t f,execute phaseSignCoordinates t a=some f ∧ Halted phaseSignCoordinates f ∧ t≤248000*p.n*p.L+41 ∧
      SignPhaseWords p (physicalX p.n ref) (physicalW p.n ref) f a raw nom ∧
      a.indices 31≤f.indices 31 ∧ ∀ x,x<a.indices 31 → f.memory x=a.memory x:=by
  intro level raw nom data dim size bank
  obtain ⟨u,h,go,hg,ut,aa,bb,front,n0,n1,rr,nwords,raws,span,el,er,ls,rs,old⟩:=
    term_from_physical_gain_signs obs flag D E m a pc frozen data dim size bank
  let c:={h with pc:=0}
  obtain ⟨ex,hh,pr,pn,mem,reg,ix⟩:=route_signed_query_to_phase c rfl
  let f:=relocateState signReconstructTerm.length (signPhaseReady c)
  have fm : f.memory=h.memory:=mem
  have fr : f.registers=h.registers:=reg
  have stable (k : ℕ) (h₁:k≠179078) (h₂:k≠131166) (h₃:k≠131167): f.indices k=h.indices k:=ix k h₁ h₂ h₃
  have f0:=stable 130803 (by decide) (by decide) (by decide);have f1:=stable 130804 (by decide) (by decide) (by decide)
  have f2:=stable 130805 (by decide) (by decide) (by decide);have f3:=stable 130806 (by decide) (by decide) (by decide)
  have top:=stable 31 (by decide) (by decide) (by decide)
  have same : inputTerm p.n f=inputTerm p.n h:=by simp only [inputTerm,fr,fm,f0,f1,f2,f3]
  have grow : a.indices 31≤f.indices 31:=by rw [top,front,aa];omega
  have actualR : f.indices 131166=h.indices 179063:=pr
  have nominalR : f.indices 131167=h.indices 130806:=pn
  have v0 : ∀ j:Fin p.n,h.memory (h.indices 130806+j.val)=a.memory (nom true+j.val):=nwords true
  have npos : 0<p.n:=by have:=p.order;omega
  have bas (side:Bool):a.indices 177002≤nom side:=by cases side <;> simp [nom,nomBase]
  refine ⟨_,f,execute_sequence _ _ _ _ _ _ _ go hg ex,halted_sequence _ _ _ hh,by omega,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,grow,fun x hx=>(congrFun fm x).trans (old x hx)⟩
  · intro j hj;rw [fm,actualR];exact raws j hj
  · rw [fm,nominalR];simpa using v0 ⟨0,npos⟩
  · intro i;rw [fm,f2];exact nwords false i
  · intro i;rw [fm,f3];exact nwords true i
  · exact ⟨by rw [f0,top];exact span.a,by rw [f1,top];exact span.b,by rw [f2,top];exact span.u,by rw [f3,top];exact span.v⟩
  · rw [same];exact el
  · rw [same];exact er
  · rw [same];exact ls
  · rw [same];exact rs
  · intro T reserved
    have bU:=bas false;have bV:=bas true
    have aa0 : h.indices 130803=a.indices 31+nom true+p.n:=aa
    have first : T+6*p.n+2≤h.indices 130803:=(reserved.trans bV).trans (by rw [aa0];omega)
    have second : T+6*p.n+2≤h.indices 130804:=first.trans (by rw [bb];omega)
    exact ⟨Or.inr (f0.symm ▸ first),Or.inr (f1.symm ▸ second),Or.inr (by rw [f2,n0];exact reserved.trans bU),
      Or.inr (by rw [f3,n1];exact reserved.trans bV)⟩
end NLARootBatch.Packed
end
