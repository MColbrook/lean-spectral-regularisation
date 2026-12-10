module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionEndpointWork

@[expose] public section

/-! Recover the already executed reference-selector layout from produced
History. The existing halted-trace uniqueness theorem identifies its
actual Root.Result and the actual dispatch frames. Reapplying producer
correctness here is a proof about the retained trace, not a second runtime
execution, a supplied span certificate or a direction oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualCall
open DeterministicSpectralRegularisation

theorem selection_weight_inputs (n : ℕ) (A : CMatrix n) (delta : ℝ) (seedProgram : Program)
    (p : NLARootLocalStagePotential.Parameters) (initial : MachineState)
    (h : NLARootLiteralFirstSelection.Result n A delta seedProgram p initial) :
    initial.indices 114012+n ≤ initial.indices 31 ∧
      (∀ i : Fin n,0 ≤ initial.memory (initial.indices 114012+i.val)) := by
  constructor
  · have hn : 2 ≤ n := by rw [←h.parameter_n];exact p.order
    have hd : 0<delta := by rw [←h.parameter_delta];exact p.delta_positive
    have hu : delta<1/2 := by rw [←h.parameter_delta];exact p.delta_half
    obtain ⟨tn,total,hh⟩:=h.history
    obtain ⟨seed,normalized,phase,radius,threshold,statistics,selectorInitial,selected,
      a,tp,tr,ts,tq,td,_,_,_,c,_,hP,_,hR,heT,_,hStats,hSI,heQ,hhQ,heD,_⟩:=hh
    obtain ⟨pT,other,heT',_,hThreshold,_⟩:=
      NLARootLiteralFirstSelection.threshold_from_radius hn hd hu c hP hR
    have hTEqual : other=threshold := Option.some.inj (heT'.symm.trans heT)
    subst other
    have hRefStats:=NLARootLiteralFirstSelection.statistics_reference
      (NLARootLiteralFirstSelection.reference_pc hThreshold.reference 0) hStats
    have hSN : statistics.indices 0=n := hStats.dimension.trans hThreshold.scalar.dimension
    have hN : selectorInitial.indices 0=n := by
      rw [hSI]
      exact (NLARootLiteralFirstSelection.selector_frame statistics 0 (by decide)).trans hSN
    have hF : selectorInitial.indices 31=statistics.indices 31 := by
      rw [hSI]
      exact NLARootLiteralFirstSelection.selector_frame statistics 31 (by decide)
    have hZeroStats : statistics.indices 120090=0 :=
      (hStats.indices 120090 (by decide) (Or.inr (by decide)) (Or.inr (by decide))).trans hThreshold.zero
    have hOneStats : statistics.indices 120091=1 :=
      (hStats.indices 120091 (by decide) (Or.inr (by decide)) (Or.inr (by decide))).trans hThreshold.one
    have hTwoStats : statistics.indices 120092=2 :=
      (hStats.indices 120092 (by decide) (Or.inr (by decide)) (Or.inr (by decide))).trans hThreshold.two
    have hZero : selectorInitial.indices 120090=0 := by
      rw [hSI]
      exact (NLARootLiteralFirstSelection.selector_frame statistics 120090 (by decide)).trans hZeroStats
    have hOne : selectorInitial.indices 120091=1 := by
      rw [hSI]
      exact (NLARootLiteralFirstSelection.selector_frame statistics 120091 (by decide)).trans hOneStats
    have hTwo : selectorInitial.indices 120092=2 := by
      rw [hSI]
      exact (NLARootLiteralFirstSelection.selector_frame statistics 120092 (by decide)).trans hTwoStats
    have hValues:=NLARootLiteralFirstSelection.selector_values statistics hZeroStats
    have hNodes : selectorInitial.indices 114001=statistics.indices 120004 := by rw [hSI];exact hValues.1
    have hAlpha : selectorInitial.indices 114002=statistics.indices 15 := by rw [hSI];exact hValues.2.1
    have hBeta : selectorInitial.indices 114003=statistics.indices 16 := by rw [hSI];exact hValues.2.2.1
    have hSources : NLAIndividualReferenceSelectorFrontData.SourcesBefore selectorInitial := by
      refine ⟨?_,?_,?_⟩
      · rw [hNodes,hN,hF]
        exact hRefStats.nodes_span
      · rw [hAlpha,hN,hF,hStats.alpha_pointer,hStats.frontier,hThreshold.scalar.dimension]
        simp only [NLALocalIterationCandidateStatisticsData.alphaBase,NLALocalIterationCandidateStatisticsData.betaBase,
          NLALocalIterationCandidateStatisticsData.pairingBase,NLALocalIterationCandidateStatisticsData.finalEnd,
          NLALocalIterationCandidateStatisticsData.transposeBase]
        omega
      · rw [hBeta,hN,hF,hStats.beta_pointer,hStats.frontier,hThreshold.scalar.dimension]
        simp only [NLALocalIterationCandidateStatisticsData.alphaBase,NLALocalIterationCandidateStatisticsData.betaBase,
          NLALocalIterationCandidateStatisticsData.pairingBase,NLALocalIterationCandidateStatisticsData.finalEnd,
          NLALocalIterationCandidateStatisticsData.transposeBase]
        omega
    have hPC : selectorInitial.pc=0 := by rw [hSI]
    obtain ⟨tq',again,heQ',hhQ',_,hRoot⟩:=NLAIndividualReferenceSelectorRoot.program_correct
      selectorInitial hPC (by rw [hN];exact hn) hSources
    have hUnique:=execute_halted_trace_unique NLAIndividualReferenceSelectorProgram.selectorProgram
      selectorInitial selected again tq tq' heQ heQ' hhQ hhQ'
    have hEqual : again=selected := hUnique.2.symm
    subst again
    have hSelectedZero : selected.indices 120090=0 :=
      (hRoot.cache.stable.metadata 120090 ⟨by decide,Or.inr (by decide),Or.inr (by decide)⟩).trans hZero
    have hSelectedOne : selected.indices 120091=1 :=
      (hRoot.cache.stable.metadata 120091 ⟨by decide,Or.inr (by decide),Or.inr (by decide)⟩).trans hOne
    have hSelectedTwo : selected.indices 120092=2 :=
      (hRoot.cache.stable.metadata 120092 ⟨by decide,Or.inr (by decide),Or.inr (by decide)⟩).trans hTwo
    obtain ⟨td',done,heD',hhD',_,_,_,_,hDIndex⟩:=
      NLARootLiteralFirstSelection.decision_correct {selected with pc:=0} rfl hSelectedZero hSelectedOne hSelectedTwo
    have hDecUnique:=execute_halted_trace_unique NLARootLiteralFirstSelection.decisionProgram
      {selected with pc:=0} {initial with pc:=5} done td td' heD heD' rfl hhD'
    rw [←hDecUnique.2] at hDIndex
    rw [hDIndex 114012 (by decide),hDIndex 31 (by decide),
      hRoot.cache.stable.weight_pointer,hRoot.cache.stable.frontier,hN]
    omega
  · intro i
    rw [(h.selector_words i).2.2]
    positivity

end NLARootFirstIndividualCall
end

