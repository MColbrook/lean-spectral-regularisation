module

public import SpectralRegularisation.Implementation.RootBatchOriginalStaticControlScalarsWork
public import SpectralRegularisation.Implementation.RootBatchOriginalStaticControlAddressesWork
public import SpectralRegularisation.Implementation.RootBatchLoggedReferenceAtGramOutputWork
public import SpectralRegularisation.Implementation.RootBatchOriginalBasesBelowLogWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLARootRecurrentSelector NLARootLocalStagePotential NLARootIndividualReference
  NLARootBatch.MomentConstruction NLARootBatch.ExactHead NLARootTerminalContinuation
theorem real_controls_after_gram {p:Parameters}{A base:CMatrix p.n}{j k G d F v u:ℕ}{X W:CMatrix p.n}{poles:Fin p.n→ℂ}
    {lv:Fin p.n→ℕ}{R:Bool→CMatrix p.n}{s a raw f:MachineState}
    (cp:IndividualCheckpoint p A base j s)(ctl:RoundControls p a)(book:LoggedReference p k G X W poles a)(below:BasesBeforeLog p.n G a)
    (initial:s.indices 31≤G)(ap:a.indices 118000=s.indices 118000)(orig:physicalE p.n a=physicalE p.n s)
    (scan:execute secondSelector v {a with pc:=0}=some raw)(grams:execute referenceIntegerGrams u {raw with pc:=0}=some f)
    (head:ReferenceHeadView lv X W poles R d F f)(up:a.indices 31≤f.indices 31)(old:∀x,x<a.indices 31 → f.memory x=a.memory x):
    LoggedReference p k G X W poles f ∧ BasesBeforeLog p.n G f ∧ f.indices 118000=s.indices 118000 ∧
      f.indices 118000+2*(p.n*p.n)≤f.indices 31 ∧ physicalE p.n f=physicalE p.n s ∧ frob (physicalE p.n f)≤p.delta ∧
      f.indices 91010=p.L ∧ f.registers 90000=p.delta ∧ f.registers 106180=p.radius ∧
      (∀i∈staticLogFields,f.indices i=a.indices i) ∧ (∀i∈oldLogPorts,f.indices i=a.indices i):=by
  have ix(i:ℕ)(hi:i∈staticLogFields):f.indices i=a.indices i:=(stationary_gram_addresses grams i hi).trans (stationary_scan_addresses scan i hi)
  have il(i:ℕ)(hi:i∈oldLogPorts):f.indices i=a.indices i:=(integer_stage_log_ports grams i hi).trans (second_scan_log_ports scan i hi)
  have re(i:ℕ)(hi:i=90000 ∨ i=106180):f.registers i=a.registers i:=(stationary_gram_scalars grams i hi).trans (stationary_scan_scalars scan i hi)
  have live0:a.indices 118000+2*(p.n*p.n)≤a.indices 31:=by
    have h:=cp.stored.live.proxy;have b:=book.logLive
    have gb:G≤a.indices 31:=by unfold recordBase at b;omega
    rw [ap];exact (show s.indices 118000+2*(p.n*p.n)≤s.indices 31 by simpa [Nat.mul_assoc] using h).trans (initial.trans gb)
  have ep:=ix 118000 (by decide)
  have eq:physicalE p.n f=physicalE p.n s:=by
    rw [←orig];unfold physicalE;rw [ep];exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ old (by simpa [Nat.mul_assoc] using live0)
  have energy: frob (physicalE p.n s)≤p.delta:=by
    have h:=(terminal_ledger_window cp.stored.seed cp.stored.ledger).1
    linarith only [h,p.delta_positive]
  refine ⟨log_and_cached_source book head up old il (ix _ (by decide)),⟨?_,?_,?_⟩,ep.trans ap,?_,eq,eq.symm ▸ energy,
    (il _ (by decide)).trans ctl.level,(re _ (Or.inl rfl)).trans ctl.delta,(re _ (Or.inr rfl)).trans ctl.radius,ix,il⟩
  · rw [ix _ (by decide)];exact below.right
  · rw [ix _ (by decide)];exact below.left
  · rw [il _ (by decide)];exact below.nodes
  · rw [ep];exact live0.trans up
end NLARootBatch.Log.Pack
end
