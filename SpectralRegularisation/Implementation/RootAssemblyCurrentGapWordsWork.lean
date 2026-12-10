module

public import SpectralRegularisation.Implementation.RootIndividualRoundClassifiedStretchWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence
/-- The physical gap words of an actually halted rescan refer to the
corrected, installed spectrum. Replaying the traced selector fixes the
same returned state by deterministic halted-trace uniqueness. -/
theorem rescan_gap_words {p:Parameters} {A base:CMatrix p.n} {j v:ℕ} {b r f:MachineState}
    (h:RoundObservation p A base j b r f)
    (ex:execute secondSelector v {b with pc:=0}=some f) (halt:Halted secondSelector f):
    ∀ i:Fin p.n, f.memory (f.indices 114010+2*i.val)=(NLASpectralBounds.nearestGap (physicalValues p.n f) i)^2:=by
  obtain ⟨t,r',out,eo,ho,_,dim,_,_,_,words,checked,_,_⟩:=traced_selection b p.n h.dimension p.order h.live h.left_inverse
  have same:out=f:=(execute_halted_trace_unique _ _ _ _ _ _ eo ex ho halt).2
  subst out
  obtain ⟨_,_,_,_,nodes⟩:=read_after_selector h.frame h.live
  let stable:=checked.cache.stable
  intro i
  have original:=computed_gap p.order r' (physicalValues p.n b) (fun k=>(words k).1) h.injective i
  have g:=congrArg Complex.re (stable.gap_words i (i.isLt.trans_eq dim.symm))
  rw [stable.gap_pointer,nodes]
  change f.memory (r'.indices 31+2*i.val)=gapSq (r'.indices 0) r'.memory (r'.indices 114001) i at g
  rw [dim] at g
  exact g.trans original
end NLARootIndividualReference
end
