module

public import SpectralRegularisation.Implementation.RootBatchReferenceGuardedActiveTicketWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction
def ticketPassIndex (k:ℕ):Prop:=ticketFetchKept k ∧ k∉[185240,185241,185242,192304,190510,190528] ∧
    pairMomentIndexPrivate (some k)=false ∧ k∉[192405,192406,192430,192431]
instance(k:ℕ):Decidable (ticketPassIndex k):=inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
theorem guarded_ticket_frame {k m q g j h i:ℕ}{F V:Fin q→Fin k→ℂ}{G:Fin k→Fin k→ℂ}{eps:ℝ}{a f:MachineState}
    (out:@GuardedTicketOutput k m q g j h i F V G eps a f):
    f.indices 31=a.indices 31+q*(q*(4*m+2)) ∧ (∀ z,ticketPassIndex z → f.indices z=a.indices z) ∧
    (∀ z,z<a.indices 31 → z<a.indices 192100 → f.memory z=a.memory z) ∧
    (∀ z,z<a.indices 31 → (∀ b,b<q → ∀ alpha,alpha<q →
      z≠measuredPairAddress (a.indices 192100) (a.indices 192101) k q g j h i alpha b ∧
      z≠measuredPairAddress (a.indices 192100) (a.indices 192101) k q g j h i alpha b+1) → f.memory z=a.memory z) ∧
    ∀ alpha beta:Fin q,‖NLAPolynomialDegree.readComplex f.memory
      (measuredPairAddress (a.indices 192100) (a.indices 192101) k q g j h i alpha.val beta.val) 0-
      (∑ y,∑ t,star (F alpha y)*G y t*V beta t)‖≤128*(k:ℝ)^2*eps:=by
  classical
  obtain ⟨b,bit,c,mem,idx,done,address,accuracy⟩:=out
  have old:c.memory=a.memory:=mem.trans bit.memory
  have cap:c.indices 31=a.indices 31:=(idx _ (by decide)).trans (bit.indices _ (by decide) (by decide))
  have ptr:c.indices 192100=a.indices 192100:=(idx _ (by decide)).trans (bit.indices _ (by decide) (by decide))
  have header:b.indices 192100=a.indices 192100:=bit.indices _ (by decide) (by decide)
  have width:b.indices 192101=a.indices 192101:=bit.indices _ (by decide) (by decide)
  have addr(alpha beta:ℕ):momentBlockAddress c alpha beta=measuredPairAddress (a.indices 192100) (a.indices 192101) k q g j h i alpha beta:=by
    simpa only [header,width] using address alpha beta
  refine ⟨done.front.trans (congrArg (fun v=>v+q*(q*(4*m+2))) cap),?_,?_,?_,?_⟩
  · intro z kept;exact (done.indices z kept.2.2.1 kept.2.2.2).trans ((idx z kept.1).trans (bit.indices z kept.1.1.1 kept.2.1))
  · intro z live below
    exact (done.outside z (cap.symm ▸ live) (Or.inl (ptr.symm ▸ below))).trans (congrFun old z)
  · intro z live elsewhere
    apply Eq.trans (b:=c.memory z) _ (congrFun old z)
    apply done.retained z (cap.symm ▸ live)
    intro b lim alpha hi;simpa only [addr] using elsewhere b lim alpha hi
  · intro alpha beta;rw [←addr];exact accuracy alpha beta
end NLARootBatch.MomentGeometry
end
