module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionStatisticsJoinWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionSelectorMeaningWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionDecisionMathWork

@[expose] public section

/-! Pure assembly of the complete approved output contract from physical
producer outputs. The later literal-input endpoint constructs the selector
trace, dispatch frames, radius maximality and complete ten-stage History;
none is an additional raw machine input or a callback closing Main. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation NLARootLocalStagePotential
open NLAIndividualReferenceSelectorSourceTransport

theorem result_of_pipeline {n : ℕ} {A : CMatrix n} {delta : ℝ}
    {seedProgram : Program} {p : Parameters} {normalized initial selected final : MachineState}
    (h : SelectionInput n A delta p normalized initial)
    (hS : NLAIndividualReferenceSelectorWeightRoot.Result initial selected)
    (hMemory : final.memory=selected.memory) (hReal : final.registers=selected.registers)
    (hIndex : ∀ i : ℕ,i≠120190 → final.indices i=selected.indices i)
    (hDecision : final.indices 120190=(if selected.indices 107800<2 then selected.indices 114016
      else if selected.indices 114013=0 then 0 else 3))
    (hLargest : ∀ j : ℤ,((2:ℝ)^j)^2 ≤ delta^2*(paperM n 0:ℝ)/
      ((2:ℝ)^40*(n:ℝ)^2*(p.L:ℝ)) → (2:ℝ)^j ≤ p.radius)
    (hHistory : ∃ a b,History n A delta seedProgram final a b) :
    Result n A delta seedProgram p final := by
  have hn : 2 ≤ n := by rw [←h.parameters.1];exact p.order
  have hnI : 2 ≤ initial.indices 0 := by rw [h.scalar.dimension];exact hn
  have hSources : NLAIndividualReferenceSelectorFrontData.SourcesBefore initial := by
    refine ⟨?_,?_,?_⟩
    · rw [h.selector_nodes,h.scalar.dimension]
      exact h.reference.nodes_span
    · rw [h.selector_alpha,h.scalar.dimension]
      exact h.statistics_spans.1
    · rw [h.selector_beta,h.scalar.dimension]
      exact h.statistics_spans.2.1
  have hs:=hS.cache.stable
  have I (i : ℕ) (hi : NLAIndividualReferenceSelectorWeightData.PublicIndex i) (hd : i≠120190) :
      final.indices i=initial.indices i := (hIndex i hd).trans (hs.metadata i hi)
  have R (i : ℕ) (hi : 24 ≤ i) : final.registers i=initial.registers i :=
    (congrFun hReal i).trans (hs.reals i hi)
  have M (a : ℕ) (ha : a < initial.indices 31) : final.memory a=initial.memory a :=
    (congrFun hMemory a).trans (hs.memory a (Or.inl ha))
  have hI (i : ℕ) (hi : i∈[0,91010,107700,107710,107800,114001,114002,114003,114004,
      120000,120001,120002,120003,120004,120005,120010,120011,120012,120013,120090,120091,120092]) :
      final.indices i=initial.indices i := by
    apply I i
    · simp only [NLAIndividualReferenceSelectorWeightData.PublicIndex]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
  have hScalar : ScalarFields n delta final := by
    apply h.scalar.transfer _ (R 90000 (by decide))
    intro i hi
    apply hI i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
    omega
  have hParameters:=h.parameters.transfer (hI 91010 (by decide)) (R 106180 (by decide))
  have hF : initial.indices 31 ≤ final.indices 31 := by
    rw [hIndex 31 (by decide),hs.frontier]
    omega
  have hRef : Reference n A delta p final := by
    apply h.reference.transfer _ hF M
    intro i hi
    apply hI i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
    omega
  have hMeaning : SelectorMeaning initial final := by
    apply selector_meaning_transfer hnI hSources _ (R 114000 (by decide)) (R 114001 (by decide)) M
    intro i hi
    apply hI i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
    omega
  have hSquares:=reference_squares_transfer h.reference (hI 120002 (by decide)) (hI 120003 (by decide)) M
  have hNodes : final.indices 114001=final.indices 120004 := by
    rw [hI 114001 (by decide),hI 120004 (by decide)]
    exact h.selector_nodes
  have hAlpha : final.indices 114002=final.indices 120010 := by
    rw [hI 114002 (by decide),hI 120010 (by decide)]
    exact h.selector_alpha
  have hBeta : final.indices 114003=final.indices 120011 := by
    rw [hI 114003 (by decide),hI 120011 (by decide)]
    exact h.selector_beta
  have hStats : ∀ i : Fin n,
      NLAPolynomialDegree.readComplex final.memory (final.indices 120010) i.val=(columnSquare n final i:ℂ) ∧
      NLAPolynomialDegree.readComplex final.memory (final.indices 120011) i.val=(rowSquare n final i:ℂ) ∧
      NLAPolynomialDegree.readComplex final.memory (final.indices 120012) i.val=1 := by
    intro i
    rw [hI 120010 (by decide),hI 120011 (by decide),hI 120012 (by decide),hSquares.1 i,hSquares.2 i]
    refine ⟨(readComplex_prefix _ _ _ _ _ M (by have:=i.isLt;have:=h.statistics_spans.1;omega)).trans
      (h.statistics_words i).1,
      (readComplex_prefix _ _ _ _ _ M (by have:=i.isLt;have:=h.statistics_spans.2.1;omega)).trans
      (h.statistics_words i).2.1,
      (readComplex_prefix _ _ _ _ _ M (by have:=i.isLt;have:=h.statistics_spans.2.2;omega)).trans
      (h.statistics_words i).2.2⟩
  have hGap (i : Fin n) :
      NLAIndividualReferenceSelector.gapSq n final.memory (final.indices 120004) i.val=
        NLAIndividualReferenceSelector.gapSq (initial.indices 0) initial.memory (initial.indices 114001) i.val := by
    rw [h.scalar.dimension,h.selector_nodes,hI 120004 (by decide)]
    apply gapSq_transport _ _ _ _ _ hn i.isLt
    intro j hj
    exact readComplex_prefix _ _ _ _ _ M (by have:=h.reference.nodes_span;omega)
  have hBad : final.indices 114013=NLAIndividualReferenceSelector.badCount final :=
    (hIndex 114013 (by decide)).trans (hs.bad.trans hMeaning.bad.symm)
  have hTotal : final.indices 114014=NLAIndividualReferenceSelector.totalWeight final := by
    apply (hIndex 114014 (by decide)).trans
    apply Eq.trans _ hMeaning.total.symm
    simpa only [NLAIndividualReferenceSelectorBestPrefix.sumBefore,NLAIndividualReferenceSelector.totalWeight] using hS.cache.total
  have hRaw : final.indices 114016=(if NLAIndividualReferenceSelector.badCount final ≤ final.indices 114004 then 0
      else if n ≤ NLAIndividualReferenceSelector.totalWeight final then 1 else 2) := by
    rw [hIndex 114016 (by decide),hI 114004 (by decide),hMeaning.bad,hMeaning.total,←h.scalar.dimension]
    exact hS.decision
  have hAllowed : final.indices 114004=if n<1048576 then 0 else final.indices 107700 := by
    rw [hI 114004 (by decide),hI 107700 (by decide)]
    exact h.allowed_bad
  have hRaw' : final.indices 114016=(if NLAIndividualReferenceSelector.badCount final ≤
      (if n<1048576 then 0 else final.indices 107700) then 0
      else if n ≤ NLAIndividualReferenceSelector.totalWeight final then 1 else 2) := by
    rw [←hAllowed]
    exact hRaw
  have hFlag : final.indices 120190=
      if n<1048576 then (if NLAIndividualReferenceSelector.badCount final=0 then 0 else 3)
      else if NLAIndividualReferenceSelector.badCount final ≤ final.indices 107700 then 0
      else if n ≤ NLAIndividualReferenceSelector.totalWeight final then 1 else 2 := by
    rw [←hIndex 107800 (by decide),←hIndex 114016 (by decide),←hIndex 114013 (by decide),hBad] at hDecision
    exact hDecision.trans (initial_dispatch_value n _ _ _ _ _ hScalar.helper_depth hRaw')
  have hBest:=NLAIndividualReferenceSelectorBestPrefix.final (by omega : 1 ≤ initial.indices 0) hS.cache.best
  have hQ : final.registers 114001=if n<1048576 then Qterm p else Q p :=
    (R 114001 (by decide)).trans h.threshold
  refine {
    parameter_n:=hParameters.1
    parameter_depth:=hParameters.2.1
    parameter_delta:=hParameters.2.2.1
    parameter_L:=hParameters.2.2.2.1
    parameter_radius:=hParameters.2.2.2.2
    saved_delta:=hScalar.delta_value
    helper_depth:=hScalar.helper_depth
    m_value:=hScalar.m_value
    k_value:=hScalar.k_value
    largest_radius:=hLargest
    reference:=hRef
    history:=hHistory
    selector_nodes:=hNodes
    selector_alpha:=hAlpha
    selector_beta:=hBeta
    selector_radius:=(R 114000 (by decide)).trans h.radius
    threshold:=hQ
    allowed_bad:=hAllowed
    statistics_spans:=?_
    statistics_words:=hStats
    gap_positive:=fun i=>(reference_gap_inverse_square hn hRef i).1
    score:=?_
    selector_words:=?_
    bad:=hBad
    total:=hTotal
    selected_index:=?_
    activation:=?_
    inactive:=?_
    raw_flag:=hRaw
    flag:=hFlag
    terminal_return:=?_
    accelerated_return:=?_
    depth_bound:=hMeaning.depth.trans_le h.depth_bound }
  · rw [hI 120010 (by decide),hI 120011 (by decide),hI 120012 (by decide)]
    exact ⟨h.statistics_spans.1.trans hF,h.statistics_spans.2.1.trans hF,h.statistics_spans.2.2.trans hF⟩
  · intro i
    have hg:=(reference_gap_inverse_square hn hRef i).1
    have ha:=congrArg Complex.re (hStats i).1
    have hb:=congrArg Complex.re (hStats i).2.1
    simp only [NLAPolynomialDegree.readComplex,Complex.ofReal_re] at ha hb
    unfold NLAIndividualReferenceSelector.score
    rw [hScalar.dimension,hNodes]
    dsimp only
    rw [if_neg (ne_of_gt hg),hAlpha,hBeta,ha,hb]
  · intro i
    refine ⟨?_,?_,?_⟩
    · rw [hIndex 114010 (by decide),hs.gap_pointer,hGap i,hMemory]
      exact hs.gap_words i.val (by simpa only [h.scalar.dimension] using i.isLt)
    · rw [hIndex 114011 (by decide),hs.score_pointer,hMemory,hMeaning.score i.val (by simpa only [h.scalar.dimension] using i.isLt)]
      exact hs.score_words i.val (by simpa only [h.scalar.dimension] using i.isLt)
    · rw [hIndex 114012 (by decide),hs.weight_pointer,hMemory,hMeaning.weight i.val (by simpa only [h.scalar.dimension] using i.isLt)]
      exact hS.cache.words i.val (by simpa only [h.scalar.dimension] using i.isLt)
  · have hBestN : selected.indices 114015<n := by simpa only [h.scalar.dimension] using hBest.1
    refine ⟨by rw [hIndex 114015 (by decide)];exact hBestN,?_,?_⟩
    · intro i hi
      rw [hIndex 114015 (by decide),hMeaning.weight i (by simpa only [h.scalar.dimension] using hi),
        hMeaning.weight (selected.indices 114015) hBest.1]
      exact hBest.2.1 i (by simpa only [h.scalar.dimension] using hi)
    · intro i hi
      rw [hIndex 114015 (by decide)] at hi ⊢
      rw [hMeaning.weight i (by rw [h.scalar.dimension];omega),hMeaning.weight (selected.indices 114015) hBest.1]
      exact hBest.2.2 i hi
  · intro i ha
    exact NLAIndividualReferenceSelector.active_weight_spec final
      (by rw [hScalar.dimension];exact hn) i.val (by rw [hScalar.dimension];exact i.isLt) ha
  · intro i ha
    exact NLAIndividualReferenceSelectorWeightMath.inactive_weight final i.val ha
  · intro hSmall hZero i
    have hBadZero : NLAIndividualReferenceSelector.badCount final=0 := by
      rw [if_pos hSmall] at hFlag
      by_contra hb
      rw [if_neg hb] at hFlag
      omega
    have hi:=bad_zero_all final hBadZero i.val (by rw [hScalar.dimension];exact i.isLt)
    simpa only [hQ,if_pos hSmall] using hi
  · intro hLarge hZero
    have hb:=accelerated_return_count n (NLAIndividualReferenceSelector.badCount final)
      (final.indices 107700) (NLAIndividualReferenceSelector.totalWeight final) (final.indices 120190) hLarge hFlag hZero
    simpa only [hScalar.m_value] using hb

end NLARootLiteralFirstSelection
end
