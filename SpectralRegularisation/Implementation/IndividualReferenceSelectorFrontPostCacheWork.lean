module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorFrontMeaningWork

@[expose] public section

/-! Reading the actual current score extends the exact count/max prefix.
Both current gap and score words came from the preceding executed point. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorFrontPostCache
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorFrontData NLAIndividualReferenceSelectorFrontMeaning

theorem post_cache {initial s : MachineState} {j : ℕ} (h : Cache initial j s)
    (hGap : readComplex s.memory (initial.indices 31) j=
      (gapSq (initial.indices 0) initial.memory (initial.indices 114001) j:ℂ))
    (hScore : readComplex s.memory (initial.indices 31+2*initial.indices 0) j=
      (NLAIndividualReferenceSelector.score initial j:ℂ)) :
    Cache initial (j+1) (NLAIndividualReferenceSelectorFrontPost.finished s) := by
  have I (i : ℕ) (hi : i≠114165 ∧ i≠114164 ∧ i≠114013 ∧ i≠114106) :
      (NLAIndividualReferenceSelectorFrontPost.finished s).indices i=s.indices i :=
    NLAIndividualReferenceSelectorFrontPost.finished_indices s i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have R (i : ℕ) (hi : i≠12 ∧ i≠18 ∧ i≠14) :
      (NLAIndividualReferenceSelectorFrontPost.finished s).registers i=s.registers i :=
    NLAIndividualReferenceSelectorFrontPost.finished_registers s i hi.1 hi.2.1 hi.2.2
  have hv:=NLAIndividualReferenceSelectorFrontPost.finished_values s
  have hc : (NLAIndividualReferenceSelectorFrontPost.finished s).indices 114106=j+1 := by
    simpa only [h.counter] using hv.1
  have hb : (NLAIndividualReferenceSelectorFrontPost.finished s).indices 114013=badBefore initial (j+1) := by
    rw [badBefore_succ]
    simpa only [h.bad_count,post_bad_increment h hScore] using hv.2.1
  have hm : (NLAIndividualReferenceSelectorFrontPost.finished s).registers 14=maxBefore initial (j+1) := by
    rw [maxBefore_succ]
    simpa only [h.maximum,post_ratio h hScore] using hv.2.2
  refine {
    zero:=(I _ (by decide)).trans h.zero
    one:=(I _ (by decide)).trans h.one
    two:=(I _ (by decide)).trans h.two
    count:=(I _ (by decide)).trans h.count
    nodes:=(I _ (by decide)).trans h.nodes
    alpha:=(I _ (by decide)).trans h.alpha
    beta:=(I _ (by decide)).trans h.beta
    gap:=(I _ (by decide)).trans h.gap
    score:=(I _ (by decide)).trans h.score
    source_frontier:=(I _ (by decide)).trans h.source_frontier
    output_end:=(I _ (by decide)).trans h.output_end
    gap_public:=(I _ (by decide)).trans h.gap_public
    score_public:=(I _ (by decide)).trans h.score_public
    weights_public:=(I _ (by decide)).trans h.weights_public
    counter:=hc
    bad_count:=hb
    maximum:=hm
    q_squared:=(R _ (by decide)).trans h.q_squared
    ratio_factor:=(R _ (by decide)).trans h.ratio_factor
    active_cutoff:=(R _ (by decide)).trans h.active_cutoff
    metadata:=?_
    reals:=?_
    memory:=?_
    gap_words:=?_
    score_words:=?_
  }
  · intro i hi
    exact (I i (by rcases hi with ⟨_,ho,hp⟩;omega)).trans (h.metadata i hi)
  · intro i hi
    exact (R i (by omega)).trans (h.reals i hi)
  · exact h.memory
  · intro i hi
    by_cases hOld : i<j
    · exact h.gap_words i hOld
    · have he : i=j := by omega
      subst i
      exact hGap
  · intro i hi
    by_cases hOld : i<j
    · exact h.score_words i hOld
    · have he : i=j := by omega
      subst i
      exact hScore

end NLAIndividualReferenceSelectorFrontPostCache
end
