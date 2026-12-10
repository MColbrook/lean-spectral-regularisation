module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorFrontRootWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorWeightDataWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPowerLoopWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorSourceTransportWork

@[expose] public section

/-! The physical front and squaring producer construct every stable
weight-loop premise. No supplied depth/table/score is left at this join. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorPowerJoin
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorWeightData NLAIndividualReferenceSelectorPowerMath

theorem stable_after_power {initial before after : MachineState}
    (h : NLAIndividualReferenceSelectorFrontRoot.Result initial before)
    (hp : NLAIndividualReferenceSelectorPowerLoop.Result before after) : Stable initial after := by
  have hN : before.indices 0=initial.indices 0:=
    h.cache.metadata 0 (by unfold NLAIndividualReferenceSelectorFrontData.PublicIndex;decide)
  have hD : depthFor (before.registers 14)=depth initial := by
    rw [h.cache.maximum,NLAIndividualReferenceSelectorFrontData.maxBefore_final]
    rfl
  have hBase : NLAIndividualReferenceSelectorPowerState.tableBase before=
      initial.indices 31+5*initial.indices 0 := by
    simp only [NLAIndividualReferenceSelectorPowerState.tableBase,h.cache.weights_public,hN]
    omega
  have I (i : ℕ) (hi : i≠31) (hP : NLAIndividualReferenceSelectorPowerState.ProtectedIndex i) :
      after.indices i=before.indices i:=hp.metadata i hi hP
  have R (i : ℕ) (hi : i≠21) : after.registers i=before.registers i:=hp.reals i hi
  have hPrefix : ∀ a,a < initial.indices 31+5*initial.indices 0 → after.memory a=before.memory a := by
    intro a ha
    apply hp.memory a
    rw [hBase]
    exact Or.inl ha
  refine {
    dimension:=(I _ (by decide) (by unfold NLAIndividualReferenceSelectorPowerState.ProtectedIndex;decide)).trans hN
    gap_pointer:=(I _ (by decide) (by unfold NLAIndividualReferenceSelectorPowerState.ProtectedIndex;decide)).trans h.cache.gap_public
    score_pointer:=(I _ (by decide) (by unfold NLAIndividualReferenceSelectorPowerState.ProtectedIndex;decide)).trans h.cache.score_public
    weight_pointer:=(I _ (by decide) (by unfold NLAIndividualReferenceSelectorPowerState.ProtectedIndex;decide)).trans h.cache.weights_public
    frontier:=by simpa only [hBase,hD] using hp.frontier
    depth:=by simpa only [hD] using hp.depth
    table:=by simpa only [hBase] using hp.base
    bad:=?_
    factor:=(R _ (by decide)).trans h.cache.ratio_factor
    cutoff:=(R _ (by decide)).trans h.cache.active_cutoff
    metadata:=?_
    reals:=?_
    memory:=?_
    gap_words:=?_
    score_words:=?_
    table_words:=?_}
  · exact (I _ (by decide) (by unfold NLAIndividualReferenceSelectorPowerState.ProtectedIndex;decide)).trans
      (h.cache.bad_count.trans (NLAIndividualReferenceSelectorFrontData.badBefore_final initial))
  · intro i hi
    apply (I i hi.1 ?_).trans (h.cache.metadata i ?_)
    · rcases hi with ⟨_,_,hi⟩
      unfold NLAIndividualReferenceSelectorPowerState.ProtectedIndex
      omega
    · rcases hi with ⟨h31,ho,hp⟩
      unfold NLAIndividualReferenceSelectorFrontData.PublicIndex
      omega
  · intro i hi
    exact (R i (by omega)).trans (h.cache.reals i hi)
  · intro a ha
    exact (hp.memory a (by rw [hBase,hD];omega)).trans (h.cache.memory a (by omega))
  · intro i hi
    exact (NLAIndividualReferenceSelectorSourceTransport.readComplex_prefix before.memory after.memory
      (initial.indices 31+5*initial.indices 0) (initial.indices 31) i hPrefix (by omega)).trans
      (h.cache.gap_words i hi)
  · intro i hi
    exact (NLAIndividualReferenceSelectorSourceTransport.readComplex_prefix before.memory after.memory
      (initial.indices 31+5*initial.indices 0) (initial.indices 31+2*initial.indices 0) i hPrefix (by omega)).trans
      (h.cache.score_words i hi)
  · intro i hi
    have he:=hp.values i (by rw [hD];exact hi)
    simpa only [hBase] using he

end NLAIndividualReferenceSelectorPowerJoin
end
