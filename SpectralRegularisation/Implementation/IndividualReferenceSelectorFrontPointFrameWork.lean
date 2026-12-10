module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorFrontMeaningWork

@[expose] public section

/-! Exact interval frames protect every previous gap and score word when
the actual point kernel writes the next four words. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorFrontPointFrame
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorFrontData

theorem readComplex_frame (old new : ℕ → ℝ) (G S base i : ℕ)
    (hm : ∀ a,(a<G ∨ G+2 ≤ a) → (a<S ∨ S+2 ≤ a) → new a=old a)
    (hG : base+2*i+2 ≤ G ∨ G+2 ≤ base+2*i)
    (hS : base+2*i+2 ≤ S ∨ S+2 ≤ base+2*i) :
    readComplex new base i=readComplex old base i := by
  apply Complex.ext
  · exact hm _ (by omega) (by omega)
  · exact hm _ (by omega) (by omega)

theorem point_memory {initial before after : MachineState} {j : ℕ} (h : Cache initial j before)
    (hp : NLAIndividualReferenceSelectorPointRoot.Result before after) (hj : j < initial.indices 0)
    (a : ℕ) (ha : a < initial.indices 31 ∨ initial.indices 31+4*initial.indices 0 ≤ a) :
    after.memory a=initial.memory a := by
  have hG : NLAIndividualReferenceSelectorPointTail.gapAddress before=initial.indices 31+2*j := by
    simp only [NLAIndividualReferenceSelectorPointTail.gapAddress,h.gap,h.counter]
  have hS : NLAIndividualReferenceSelectorPointTail.scoreAddress before=
      initial.indices 31+2*initial.indices 0+2*j := by
    simp only [NLAIndividualReferenceSelectorPointTail.scoreAddress,h.score,h.counter]
  exact (hp.memory a (by rw [hG];omega) (by rw [hS];omega)).trans (h.memory a ha)

theorem old_gap_word {initial before after : MachineState} {j : ℕ} (h : Cache initial j before)
    (hp : NLAIndividualReferenceSelectorPointRoot.Result before after) (hj : j < initial.indices 0)
    (i : ℕ) (hi : i<j) : readComplex after.memory (initial.indices 31) i=
      readComplex before.memory (initial.indices 31) i := by
  apply readComplex_frame before.memory after.memory
    (NLAIndividualReferenceSelectorPointTail.gapAddress before)
    (NLAIndividualReferenceSelectorPointTail.scoreAddress before) (initial.indices 31) i hp.memory
  · simp only [NLAIndividualReferenceSelectorPointTail.gapAddress,h.gap,h.counter]
    omega
  · simp only [NLAIndividualReferenceSelectorPointTail.scoreAddress,h.score,h.counter]
    omega

theorem old_score_word {initial before after : MachineState} {j : ℕ} (h : Cache initial j before)
    (hp : NLAIndividualReferenceSelectorPointRoot.Result before after) (hj : j < initial.indices 0)
    (i : ℕ) (hi : i<j) : readComplex after.memory (initial.indices 31+2*initial.indices 0) i=
      readComplex before.memory (initial.indices 31+2*initial.indices 0) i := by
  apply readComplex_frame before.memory after.memory
    (NLAIndividualReferenceSelectorPointTail.gapAddress before)
    (NLAIndividualReferenceSelectorPointTail.scoreAddress before) _ i hp.memory
  · simp only [NLAIndividualReferenceSelectorPointTail.gapAddress,h.gap,h.counter]
    omega
  · simp only [NLAIndividualReferenceSelectorPointTail.scoreAddress,h.score,h.counter]
    omega

theorem point_cache {initial before after : MachineState} {j : ℕ} (h : Cache initial j before)
    (hp : NLAIndividualReferenceSelectorPointRoot.Result before after) (hj : j < initial.indices 0) :
    Cache initial j after := by
  have I (i : ℕ) (hi : i<114110 ∨ 114150 ≤ i) : after.indices i=before.indices i := hp.metadata i hi
  have R (i : ℕ) (hi : 14 ≤ i) : after.registers i=before.registers i := hp.reals i hi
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
    counter:=(I _ (by decide)).trans h.counter
    bad_count:=(I _ (by decide)).trans h.bad_count
    maximum:=(R _ (by decide)).trans h.maximum
    q_squared:=(R _ (by decide)).trans h.q_squared
    ratio_factor:=(R _ (by decide)).trans h.ratio_factor
    active_cutoff:=(R _ (by decide)).trans h.active_cutoff
    metadata:=?_
    reals:=?_
    memory:=point_memory h hp hj
    gap_words:=?_
    score_words:=?_
  }
  · intro i hi
    exact (I i (by rcases hi with ⟨_,_,hi⟩;omega)).trans (h.metadata i hi)
  · intro i hi
    exact (R i (by omega)).trans (h.reals i hi)
  · intro i hi
    exact (old_gap_word h hp hj i hi).trans (h.gap_words i hi)
  · intro i hi
    exact (old_score_word h hp hj i hi).trans (h.score_words i hi)

end NLAIndividualReferenceSelectorFrontPointFrame
end
