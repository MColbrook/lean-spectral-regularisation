module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorWeightDataWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorWeightControlWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorWeightPostWork

@[expose] public section

/-! Initialization and natural aggregation preserve all actual source
tables. The least-maximum invariant is extended by a strict comparison. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorWeightCacheSteps
open DeterministicSpectralRegularisation NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorWeightData NLAIndividualReferenceSelectorBestPrefix

def ProtectedIndex (i : ℕ) : Prop := i≠114014 ∧ i≠114015 ∧ i≠114016 ∧
  (i<114200 ∨ 114300 ≤ i)

theorem stable_index_frame {initial before after : MachineState} (h : Stable initial before)
    (hm : after.memory=before.memory) (hr : after.registers=before.registers)
    (hi : ∀ i,ProtectedIndex i → after.indices i=before.indices i) : Stable initial after := by
  refine {
    dimension:=(hi _ (by unfold ProtectedIndex;decide)).trans h.dimension
    gap_pointer:=(hi _ (by unfold ProtectedIndex;decide)).trans h.gap_pointer
    score_pointer:=(hi _ (by unfold ProtectedIndex;decide)).trans h.score_pointer
    weight_pointer:=(hi _ (by unfold ProtectedIndex;decide)).trans h.weight_pointer
    frontier:=(hi _ (by unfold ProtectedIndex;decide)).trans h.frontier
    depth:=(hi _ (by unfold ProtectedIndex;decide)).trans h.depth
    table:=(hi _ (by unfold ProtectedIndex;decide)).trans h.table
    bad:=(hi _ (by unfold ProtectedIndex;decide)).trans h.bad
    factor:=(congrFun hr 16).trans h.factor
    cutoff:=(congrFun hr 17).trans h.cutoff
    metadata:=?_
    reals:=?_
    memory:=?_
    gap_words:=?_
    score_words:=?_
    table_words:=?_}
  · intro i hp
    exact (hi i (by rcases hp with ⟨_,ho,hp⟩;unfold ProtectedIndex;omega)).trans (h.metadata i hp)
  · intro i hp
    exact (congrFun hr i).trans (h.reals i hp)
  · simpa only [hm] using h.memory
  · simpa only [hm] using h.gap_words
  · simpa only [hm] using h.score_words
  · simpa only [hm] using h.table_words

theorem initialized_cache {initial s : MachineState} (h : Stable initial s) :
    Cache initial 0 (NLAIndividualReferenceSelectorWeightControl.initialized s) := by
  have hv:=NLAIndividualReferenceSelectorWeightControl.header_values s
  refine {
    stable:=stable_index_frame h rfl rfl ?_
    counter:=hv.1
    total:=by simpa only [sumBefore_zero] using hv.2.1
    best:=?_
    one:=hv.2.2.2.2.1
    zero:=hv.2.2.2.2.2
    words:=?_}
  · intro i hi
    apply NLAIndividualReferenceSelectorWeightControl.header_indices
    all_goals rcases hi with ⟨h14,h15,h16,hp⟩;omega
  · rw [hv.2.2.1,hv.2.2.2.1]
    exact initial_best _
  · intro i hi
    omega

theorem post_stable {initial s : MachineState} (h : Stable initial s) :
    Stable initial (NLAIndividualReferenceSelectorWeightPost.finished s) := by
  apply stable_index_frame h (NLAIndividualReferenceSelectorWeightPost.finished_memory s)
    (NLAIndividualReferenceSelectorWeightPost.finished_reals s)
  intro i hi
  apply NLAIndividualReferenceSelectorWeightPost.finished_indices
  all_goals rcases hi with ⟨h14,h15,h16,hp⟩;omega

theorem post_cache {initial s : MachineState} {j : ℕ} (h : Cache initial j s)
    (hGamma : s.indices 114202=weight initial j)
    (hWord : s.memory (initial.indices 31+4*initial.indices 0+j)=(weight initial j:ℝ)) :
    Cache initial (j+1) (NLAIndividualReferenceSelectorWeightPost.finished s) := by
  have hv:=NLAIndividualReferenceSelectorWeightPost.finished_values s
  have I (i : ℕ) (hi : i≠114014 ∧ i≠114015 ∧ i≠114220 ∧ i≠114200) :
      (NLAIndividualReferenceSelectorWeightPost.finished s).indices i=s.indices i :=
    NLAIndividualReferenceSelectorWeightPost.finished_indices s i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  refine {
    stable:=post_stable h.stable
    counter:=by simpa only [h.counter] using hv.2.2.2
    total:=?_
    best:=?_
    one:=(I _ (by decide)).trans h.one
    zero:=(I _ (by decide)).trans h.zero
    words:=?_}
  · rw [sumBefore_succ]
    simpa only [h.total,hGamma] using hv.1
  · rw [hv.2.1,hv.2.2.1,h.counter,hGamma]
    exact step h.best
  · intro i hi
    rw [NLAIndividualReferenceSelectorWeightPost.finished_memory]
    by_cases hOld : i<j
    · exact h.words i hOld
    · have he : i=j:=by omega
      subst i
      exact hWord

end NLAIndividualReferenceSelectorWeightCacheSteps
end
