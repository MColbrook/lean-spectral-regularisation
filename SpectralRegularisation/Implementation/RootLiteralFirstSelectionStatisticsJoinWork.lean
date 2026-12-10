module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionThresholdJoinWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionStatisticsMeaningWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionDepthWork

@[expose] public section

/-! Execute the paired statistics kernel and the seven actual selector
setters. Every source span, alpha/beta word, ordinary pairing and search
depth is a produced invariant. The exact quadratic kernels retain their
original attribution and clocks. This code still stops before any update. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation NLARootLocalStagePotential

structure SelectionInput (n : ℕ) (A : CMatrix n) (delta : ℝ)
    (p : Parameters) (normalized s : MachineState) : Prop where
  scalar : ScalarFields n delta s
  parameters : ParameterWords n delta s p
  reference : Reference n A delta p s
  memory : ∀ a : ℕ,a<normalized.indices 31 → s.memory a=normalized.memory a
  frontier : s.indices 31=normalized.indices 31+2*(n*n)+8*n
  cached_n : s.indices 120000=n
  cached_b : s.indices 120001=normalized.indices 91086
  cached_x : s.indices 120002=normalized.indices 91088
  cached_w : s.indices 120003=normalized.indices 91089
  cached_nodes : s.indices 120004=normalized.indices 91081
  cached_frontier : s.indices 120005=normalized.indices 31
  zero : s.indices 120090=0
  one : s.indices 120091=1
  two : s.indices 120092=2
  radius : s.registers 114000=p.radius
  threshold : s.registers 114001=if n<1048576 then Qterm p else Q p
  allowed_bad : s.indices 114004=if n<1048576 then 0 else s.indices 107700
  selector_nodes : s.indices 114001=s.indices 120004
  selector_alpha : s.indices 114002=s.indices 120010
  selector_beta : s.indices 114003=s.indices 120011
  statistics_spans : s.indices 120010+2*n ≤ s.indices 31 ∧
    s.indices 120011+2*n ≤ s.indices 31 ∧ s.indices 120012+2*n ≤ s.indices 31
  statistics_words : ∀ i : Fin n,
    NLAPolynomialDegree.readComplex s.memory (s.indices 120010) i.val=(columnSquare n s i:ℂ) ∧
    NLAPolynomialDegree.readComplex s.memory (s.indices 120011) i.val=(rowSquare n s i:ℂ) ∧
    NLAPolynomialDegree.readComplex s.memory (s.indices 120012) i.val=1
  depth_bound : NLAIndividualReferenceSelector.depth s ≤ 2048*n*p.L+2

theorem statistics_values_dimension {n : ℕ} {initial final : MachineState}
    {A : CMatrix n} {delta : ℝ} {p : Parameters}
    (hRef : Reference n A delta p initial)
    (hX : initial.indices 15=initial.indices 120002)
    (hW : initial.indices 16=initial.indices 120003)
    (h : NLALocalIterationCandidateStatisticsData.Result initial final) :
    ∀ i : Fin n,
      NLAPolynomialDegree.readComplex final.memory (final.indices 15) i.val=(columnSquare n initial i:ℂ) ∧
      NLAPolynomialDegree.readComplex final.memory (final.indices 16) i.val=(rowSquare n initial i:ℂ) ∧
      NLAPolynomialDegree.readComplex final.memory (final.indices 17) i.val=1 := by
  have hn:=hRef.dimension
  subst n
  exact statistics_values hRef hX hW h

theorem statistics_selector_input {n : ℕ} {A : CMatrix n} {delta : ℝ}
    {p : Parameters} {normalized threshold : MachineState}
    (h : ThresholdState n A delta p normalized threshold) :
    ∃ (ts : ℕ) (statistics : MachineState),
      execute NLALocalIterationCandidateStatisticsProgram.statisticsProgram ts {threshold with pc:=0}=some statistics ∧
      Halted NLALocalIterationCandidateStatisticsProgram.statisticsProgram statistics ∧
      NLALocalIterationCandidateStatisticsData.Result {threshold with pc:=0} statistics ∧
      ts ≤ 1000*(n+1)^2 ∧
      SelectionInput n A delta p normalized {selectorReady statistics with pc:=0} := by
  have hXSpan : threshold.indices 15+2*(threshold.indices 0*threshold.indices 0) ≤ threshold.indices 31 := by
    rw [h.input_x,h.scalar.dimension]
    exact h.reference.x_span
  have hWSpan : threshold.indices 16+2*(threshold.indices 0*threshold.indices 0) ≤ threshold.indices 31 := by
    rw [h.input_w,h.scalar.dimension]
    exact h.reference.w_span
  obtain ⟨ts,statistics,he,hh,_,ht,hs⟩:=
    NLALocalIterationCandidateStatisticsExecution.statisticsProgram_correct {threshold with pc:=0} rfl hXSpan hWSpan
  let ready : MachineState := {selectorReady statistics with pc:=0}
  have I (i : ℕ) (hi : i∉[114001,114002,114003,120010,120011,120012,120013]) :
      ready.indices i=statistics.indices i := selector_frame statistics i hi
  have S (i : ℕ) (hlo : 47200 ≤ i) (ha : i<59000 ∨ 59106 ≤ i)
      (hb : i<113600 ∨ 113700 ≤ i) : statistics.indices i=threshold.indices i :=hs.indices i hlo ha hb
  have R (i : ℕ) : ready.registers i=statistics.registers i :=
    congrFun (setters_memory_reals statistics).2.2.2 i
  have M : ready.memory=statistics.memory := (setters_memory_reals statistics).2.2.1
  have hF : ready.indices 31=normalized.indices 31+2*(n*n)+8*n := by
    rw [I 31 (by decide),hs.frontier,h.scalar.dimension,h.frontier]
    exact (NLALocalIterationCandidateStatisticsGeometry.layout _ _).2.2.2.2.2
  have hScalarStats : ScalarFields n delta statistics := by
    apply h.scalar.transfer _ (hs.registers 90000 (by decide))
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact hs.dimension
    all_goals exact S _ (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  have hScalarReady : ScalarFields n delta ready :=
    (selector_scalar hScalarStats).transfer (fun _ _=>rfl) rfl
  have hWordsReady : ParameterWords n delta ready p := h.parameters.transfer
    ((I 91010 (by decide)).trans (S 91010 (by decide) (Or.inr (by decide)) (Or.inl (by decide))))
    ((R 106180).trans (hs.registers 106180 (by decide)))
  have hRefStats : Reference n A delta p statistics := statistics_reference (reference_pc h.reference 0) hs
  have hRefReady : Reference n A delta p ready := by
    apply hRefStats.transfer _ _ _
    · intro i hi
      apply I i
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
      omega
    · rw [I 31 (by decide)]
    · intro a ha
      exact congrFun M a
  have V (i : ℕ) (hi : i∈[120000,120001,120002,120003,120004,120005,120090,120091,120092]) :
      ready.indices i=threshold.indices i := by
    apply (I i _).trans (S i _ _ _)
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;omega
  have hz : statistics.indices 120090=0 :=
    (S 120090 (by decide) (Or.inr (by decide)) (Or.inr (by decide))).trans h.zero
  have hv:=selector_values statistics hz
  have hNode : ready.indices 114001=ready.indices 120004 :=
    hv.1.trans (I 120004 (by decide)).symm
  have hAlpha : ready.indices 114002=ready.indices 120010 := hv.2.1.trans hv.2.2.2.1.symm
  have hBeta : ready.indices 114003=ready.indices 120011 := hv.2.2.1.trans hv.2.2.2.2.1.symm
  have hRadius : ready.registers 114000=p.radius :=
    (R 114000).trans ((hs.registers 114000 (by decide)).trans h.radius)
  have hMemThreshold (a : ℕ) (ha : a<threshold.indices 31) : ready.memory a=threshold.memory a :=
    (congrFun M a).trans (hs.memory a (Or.inl ha))
  have hSquares:=reference_squares_transfer h.reference
    (V 120002 (by decide)) (V 120003 (by decide)) hMemThreshold
  have hValues:=statistics_values_dimension (reference_pc h.reference 0) h.input_x h.input_w hs
  have hStatsWords : ∀ i : Fin n,
      NLAPolynomialDegree.readComplex ready.memory (ready.indices 120010) i.val=(columnSquare n ready i:ℂ) ∧
      NLAPolynomialDegree.readComplex ready.memory (ready.indices 120011) i.val=(rowSquare n ready i:ℂ) ∧
      NLAPolynomialDegree.readComplex ready.memory (ready.indices 120012) i.val=1 := by
    intro i
    rw [M,hv.2.2.2.1,hv.2.2.2.2.1,hv.2.2.2.2.2.1,hSquares.1 i,hSquares.2 i]
    exact hValues i
  have hSpans : ready.indices 120010+2*n ≤ ready.indices 31 ∧
      ready.indices 120011+2*n ≤ ready.indices 31 ∧ ready.indices 120012+2*n ≤ ready.indices 31 := by
    rw [hv.2.2.2.1,hv.2.2.2.2.1,hv.2.2.2.2.2.1,I 31 (by decide),hs.alpha_pointer,hs.beta_pointer,
      hs.pairing_pointer,hs.frontier,h.scalar.dimension]
    simp only [NLALocalIterationCandidateStatisticsData.alphaBase,NLALocalIterationCandidateStatisticsData.betaBase,
      NLALocalIterationCandidateStatisticsData.pairingBase,NLALocalIterationCandidateStatisticsData.finalEnd,
      NLALocalIterationCandidateStatisticsData.transposeBase]
    omega
  have hDepth : NLAIndividualReferenceSelector.depth ready ≤ 2048*n*p.L+2 := by
    apply reference_selector_depth n A delta p ready hWordsReady.1 hRefReady hNode hRadius
    · intro i
      have ha:=congrArg Complex.re (hStatsWords i).1
      simpa only [NLAPolynomialDegree.readComplex,Complex.ofReal_re,hAlpha] using ha
    · intro i
      have hb:=congrArg Complex.re (hStatsWords i).2.1
      simpa only [NLAPolynomialDegree.readComplex,Complex.ofReal_re,hBeta] using hb
  refine ⟨ts,statistics,he,hh,hs,?_,?_⟩
  · exact ht.trans (by simpa only [h.scalar.dimension] using
      NLALocalIterationCandidateStatisticsGeometry.clock_quadratic (threshold.indices 0))
  · refine ⟨hScalarReady,hWordsReady,hRefReady,?_,hF,
      (V 120000 (by decide)).trans h.cached_n,(V 120001 (by decide)).trans h.cached_b,
      (V 120002 (by decide)).trans h.cached_x,(V 120003 (by decide)).trans h.cached_w,
      (V 120004 (by decide)).trans h.cached_nodes,(V 120005 (by decide)).trans h.cached_frontier,
      (V 120090 (by decide)).trans h.zero,(V 120091 (by decide)).trans h.one,
      (V 120092 (by decide)).trans h.two,hRadius,
      (R 114001).trans ((hs.registers 114001 (by decide)).trans h.threshold),?_,
      hNode,hAlpha,hBeta,hSpans,hStatsWords,hDepth⟩
    · intro a ha
      exact (hMemThreshold a (by rw [h.frontier];exact ha)).trans (congrFun h.memory a)
    · rw [I 114004 (by decide),S 114004 (by decide) (Or.inr (by decide)) (Or.inr (by decide)),h.allowed_bad]
      rw [I 107700 (by decide),S 107700 (by decide) (Or.inr (by decide)) (Or.inl (by decide))]

end NLARootLiteralFirstSelection
end
