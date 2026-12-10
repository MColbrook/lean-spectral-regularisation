module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorFrontDataWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorSourceTransportWork

@[expose] public section

/-! Every source comparison is transported only on its valid physical
range. Exact current point words imply the subsequent count/max updates. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorFrontMeaning
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorFrontData NLAIndividualReferenceSelectorSourceTransport

theorem source_word {initial s : MachineState} {j : ℕ} (h : Cache initial j s)
    (base i : ℕ) (hSource : base+2*initial.indices 0 ≤ initial.indices 31)
    (hi : i < initial.indices 0) : readComplex s.memory base i=readComplex initial.memory base i := by
  apply readComplex_prefix initial.memory s.memory (initial.indices 31) base i
  · intro a ha
    exact h.memory a (Or.inl ha)
  · omega

theorem point_gap {initial s : MachineState} {j : ℕ} (h : Cache initial j s)
    (hn : 2 ≤ initial.indices 0) (hb : SourcesBefore initial) (hj : j < initial.indices 0) :
    NLAIndividualReferenceSelectorPointCache.pointGap s=
      gapSq (initial.indices 0) initial.memory (initial.indices 114001) j := by
  unfold NLAIndividualReferenceSelectorPointCache.pointGap
  rw [h.count,h.nodes,h.counter]
  exact gapSq_transport initial.memory s.memory (initial.indices 0) (initial.indices 114001) j hn hj
    (fun i hi=>source_word h _ i hb.nodes hi)

theorem point_score {initial s : MachineState} {j : ℕ} (h : Cache initial j s)
    (hn : 2 ≤ initial.indices 0) (hb : SourcesBefore initial) (hj : j < initial.indices 0) :
    NLAIndividualReferenceSelectorPointCache.pointScore s=NLAIndividualReferenceSelector.score initial j := by
  have hA : s.memory (initial.indices 114002+2*j)=initial.memory (initial.indices 114002+2*j) :=
    h.memory _ (Or.inl (by have hSpan:=hb.alpha;omega))
  have hB : s.memory (initial.indices 114003+2*j)=initial.memory (initial.indices 114003+2*j) :=
    h.memory _ (Or.inl (by have hSpan:=hb.beta;omega))
  simp only [NLAIndividualReferenceSelectorPointCache.pointScore,NLAIndividualReferenceSelector.score,
    point_gap h hn hb hj,h.alpha,h.beta,h.counter,hA,hB]

theorem point_separate {initial s : MachineState} {j : ℕ} (h : Cache initial j s)
    (hj : j < initial.indices 0) : NLAIndividualReferenceSelectorPointTail.gapAddress s+2 ≤
      NLAIndividualReferenceSelectorPointTail.scoreAddress s := by
  simp only [NLAIndividualReferenceSelectorPointTail.gapAddress,
    NLAIndividualReferenceSelectorPointTail.scoreAddress,h.gap,h.score,h.counter]
  omega

theorem point_words {initial before after : MachineState} {j : ℕ} (h : Cache initial j before)
    (hn : 2 ≤ initial.indices 0) (hb : SourcesBefore initial) (hj : j < initial.indices 0)
    (hp : NLAIndividualReferenceSelectorPointRoot.Result before after) :
    readComplex after.memory (initial.indices 31) j=
        (gapSq (initial.indices 0) initial.memory (initial.indices 114001) j:ℂ) ∧
      readComplex after.memory (initial.indices 31+2*initial.indices 0) j=
        (NLAIndividualReferenceSelector.score initial j:ℂ) := by
  have hg:=hp.gap
  have hs:=hp.score
  rw [h.gap,h.counter,point_gap h hn hb hj] at hg
  rw [h.score,h.counter,point_score h hn hb hj] at hs
  exact ⟨hg,hs⟩

theorem post_score {initial s : MachineState} {j : ℕ} (h : Cache initial j s)
    (hWord : readComplex s.memory (initial.indices 31+2*initial.indices 0) j=
      (NLAIndividualReferenceSelector.score initial j:ℂ)) :
    NLAIndividualReferenceSelectorFrontPost.scoreValue s=NLAIndividualReferenceSelector.score initial j := by
  have hr:=congrArg Complex.re hWord
  simpa only [NLAIndividualReferenceSelectorFrontPost.scoreValue,h.score,h.counter,readComplex,Complex.ofReal_re] using hr

theorem post_ratio {initial s : MachineState} {j : ℕ} (h : Cache initial j s)
    (hWord : readComplex s.memory (initial.indices 31+2*initial.indices 0) j=
      (NLAIndividualReferenceSelector.score initial j:ℂ)) :
    NLAIndividualReferenceSelectorFrontPost.ratioValue s=ratioSq initial j := by
  rw [NLAIndividualReferenceSelectorFrontPost.ratioValue,h.ratio_factor,post_score h hWord]
  unfold ratioSq
  ring

theorem post_bad_increment {initial s : MachineState} {j : ℕ} (h : Cache initial j s)
    (hWord : readComplex s.memory (initial.indices 31+2*initial.indices 0) j=
      (NLAIndividualReferenceSelector.score initial j:ℂ)) :
    NLAIndividualReferenceSelectorFrontPost.badIncrement s=
      (if (initial.registers 114001)^2<NLAIndividualReferenceSelector.score initial j then 1 else 0) := by
  simp only [NLAIndividualReferenceSelectorFrontPost.badIncrement,h.q_squared,post_score h hWord]

end NLAIndividualReferenceSelectorFrontMeaning
end
