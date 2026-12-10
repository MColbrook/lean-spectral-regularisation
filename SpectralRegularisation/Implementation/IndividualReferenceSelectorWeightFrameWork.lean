module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorWeightMeaningWork

@[expose] public section

/-! One actual weight write preserves every source, paired gap/score,
power-table word and previous weight. All disjointness is derived from
the physical output layout and the current bounded index. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorWeightFrame
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorWeightData NLAIndividualReferenceSelectorWeightMeaning

theorem readComplex_frame (old new : ℕ → ℝ) (W base i : ℕ)
    (hm : ∀ a,a≠W → new a=old a)
    (hSep : base+2*i+2 ≤ W ∨ W+1 ≤ base+2*i) :
    readComplex new base i=readComplex old base i := by
  apply Complex.ext
  · exact hm _ (by omega)
  · exact hm _ (by omega)

theorem point_stable {initial before after : MachineState} {j g : ℕ}
    (h : Cache initial j before) (hp : NLAIndividualReferenceSelectorGreedyResult.Result before g after)
    (hj : j < initial.indices 0) : Stable initial after := by
  have I (i : ℕ) (hi : NLAIndividualReferenceSelectorGreedyCode.ProtectedIndex i) :
      after.indices i=before.indices i:=hp.metadata i hi
  have R (i : ℕ) (hi : NLAIndividualReferenceSelectorGreedyCode.ProtectedReal i) :
      after.registers i=before.registers i:=hp.reals i hi
  have hW:=weight_address h
  refine {
    dimension:=(I _ (by unfold NLAIndividualReferenceSelectorGreedyCode.ProtectedIndex;decide)).trans h.stable.dimension
    gap_pointer:=(I _ (by unfold NLAIndividualReferenceSelectorGreedyCode.ProtectedIndex;decide)).trans h.stable.gap_pointer
    score_pointer:=(I _ (by unfold NLAIndividualReferenceSelectorGreedyCode.ProtectedIndex;decide)).trans h.stable.score_pointer
    weight_pointer:=(I _ (by unfold NLAIndividualReferenceSelectorGreedyCode.ProtectedIndex;decide)).trans h.stable.weight_pointer
    frontier:=(I _ (by unfold NLAIndividualReferenceSelectorGreedyCode.ProtectedIndex;decide)).trans h.stable.frontier
    depth:=(I _ (by unfold NLAIndividualReferenceSelectorGreedyCode.ProtectedIndex;decide)).trans h.stable.depth
    table:=(I _ (by unfold NLAIndividualReferenceSelectorGreedyCode.ProtectedIndex;decide)).trans h.stable.table
    bad:=(I _ (by unfold NLAIndividualReferenceSelectorGreedyCode.ProtectedIndex;decide)).trans h.stable.bad
    factor:=(R _ (by unfold NLAIndividualReferenceSelectorGreedyCode.ProtectedReal;decide)).trans h.stable.factor
    cutoff:=(R _ (by unfold NLAIndividualReferenceSelectorGreedyCode.ProtectedReal;decide)).trans h.stable.cutoff
    metadata:=?_
    reals:=?_
    memory:=?_
    gap_words:=?_
    score_words:=?_
    table_words:=?_}
  · intro i hi
    apply (I i ?_).trans (h.stable.metadata i hi)
    rcases hi with ⟨_,_,hi⟩
    unfold NLAIndividualReferenceSelectorGreedyCode.ProtectedIndex
    omega
  · intro i hi
    apply (R i ?_).trans (h.stable.reals i hi)
    unfold NLAIndividualReferenceSelectorGreedyCode.ProtectedReal
    omega
  · intro a ha
    exact (hp.memory a (by rw [hW];omega)).trans (h.stable.memory a ha)
  · intro i hi
    apply (readComplex_frame before.memory after.memory
      (NLAIndividualReferenceSelectorGreedyCode.weightAddress before) (initial.indices 31) i hp.memory ?_).trans
      (h.stable.gap_words i hi)
    rw [hW]
    omega
  · intro i hi
    apply (readComplex_frame before.memory after.memory
      (NLAIndividualReferenceSelectorGreedyCode.weightAddress before) (initial.indices 31+2*initial.indices 0) i hp.memory ?_).trans
      (h.stable.score_words i hi)
    rw [hW]
    omega
  · intro i hi
    exact (hp.memory _ (by rw [hW];omega)).trans (h.stable.table_words i hi)

theorem point_cache {initial before after : MachineState} {j g : ℕ}
    (h : Cache initial j before) (hp : NLAIndividualReferenceSelectorGreedyResult.Result before g after)
    (hj : j < initial.indices 0) : Cache initial j after := by
  have I (i : ℕ) (hi : NLAIndividualReferenceSelectorGreedyCode.ProtectedIndex i) :
      after.indices i=before.indices i:=hp.metadata i hi
  refine {
    stable:=point_stable h hp hj
    counter:=(I _ (by unfold NLAIndividualReferenceSelectorGreedyCode.ProtectedIndex;decide)).trans h.counter
    total:=(I _ (by unfold NLAIndividualReferenceSelectorGreedyCode.ProtectedIndex;decide)).trans h.total
    best:=?_
    one:=(I _ (by unfold NLAIndividualReferenceSelectorGreedyCode.ProtectedIndex;decide)).trans h.one
    zero:=(I _ (by unfold NLAIndividualReferenceSelectorGreedyCode.ProtectedIndex;decide)).trans h.zero
    words:=?_}
  · rw [I 114015 (by unfold NLAIndividualReferenceSelectorGreedyCode.ProtectedIndex;decide),
      I 114220 (by unfold NLAIndividualReferenceSelectorGreedyCode.ProtectedIndex;decide)]
    exact h.best
  · intro i hi
    exact (hp.memory _ (by rw [weight_address h];omega)).trans (h.words i hi)

end NLAIndividualReferenceSelectorWeightFrame
end
