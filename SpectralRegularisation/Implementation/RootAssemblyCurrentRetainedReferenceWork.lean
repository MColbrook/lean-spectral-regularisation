module

public import SpectralRegularisation.Implementation.RootIndividualRoundClassifiedStretchWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open DeterministicSpectralRegularisation Matrix NLARootLocalStagePotential NLARootRecurrentSelector NLAIndividualReferenceSelector NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator

/-- Physical words required by the retained-child call after any accepted
individual stretch, at any accelerated depth. All reference fields refer
to the very matrix and inverse present after that scan. -/
theorem current_retained_reference {p:Parameters} {A base:CMatrix p.n} {j:ℕ} {b r f:MachineState}
    (h:RoundObservation p A base j b r f) (large:accelerated p) (stop:f.indices 114016=0):
    f.indices 0=p.n ∧ f.registers 114001=Q p ∧
    (∀ i:Fin p.n, f.memory (f.indices 114011+2*i.val)=score r i) ∧
    f.indices 114013=badCount r ∧ f.indices 114013≤paperM p.n p.depth ∧
    physicalX p.n f*physicalW p.n f=1 ∧ physicalW p.n f*physicalX p.n f=1 ∧
    physicalB p.n f=physicalX p.n f*diagonal (physicalValues p.n f)*physicalW p.n f ∧
    Function.Injective (physicalValues p.n f) ∧
    (∀ i:Fin p.n, f.memory (f.indices 114011+2*i.val)≤(f.registers 114001)^2 →
      ‖basisProjector (physicalX p.n f) (physicalW p.n f) i‖≤(f.registers 114001)*NLASpectralBounds.nearestGap (physicalValues p.n f) i):=by
  let st:=h.result.cache.stable
  have gate:¬p.n<1048576:=not_lt.mpr large.2
  have cut:f.registers 114001=Q p:=(st.reals _ (by decide)).trans (by simpa only [if_neg gate] using h.threshold)
  have vals (i:Fin p.n): f.memory (f.indices 114011+2*i.val)=score r i:=by
    have z:=congrArg Complex.re (st.score_words i (lt_of_lt_of_eq i.isLt h.scan_dimension.symm))
    rw [st.score_pointer]
    exact z
  obtain ⟨B,_,X,W,V⟩:=read_after_selector h.frame h.live
  obtain classified:=classified_individual_exit h large (by omega)
  rcases classified with ⟨_,maxBad,_,_,good⟩|⟨other,_⟩
  · refine ⟨st.dimension.trans h.scan_dimension,cut,vals,st.bad,maxBad,?_,?_,?_,?_,?_⟩
    · simpa only [X,W] using h.right_inverse
    · simpa only [X,W] using h.left_inverse
    · simpa only [B,X,W,V] using h.diagonalization
    · simpa only [V] using h.injective
    · intro i eligible
      have rr:=st.reals 114001 (by decide)
      rw [vals i,rr] at eligible
      have l:i.val∈retainedAfterScan r:=List.mem_filter.mpr ⟨List.mem_range.mpr (i.isLt.trans_eq h.scan_dimension.symm),by simpa using eligible⟩
      simpa only [X,W,V,cut] using good i l
  · omega
end NLARootIndividualReference
end
