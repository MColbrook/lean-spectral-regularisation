module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionStatisticsJoinWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionChainWork

@[expose] public section

/-! Retain the exact produced execution history and all caller frames.
The scalar/matrix certificates describe their actual intermediate snapshots;
they are never asserted wholesale on scratch-modified final states. Every
premise is an output of one of the literal endpoint's ten concrete stages. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation NLARootLocalStagePotential

theorem threshold_actual_frames (initial final : MachineState)
    (he : execute thresholdProgram 10 initial=some final)
    (hp : initial.pc=0) (hr : 0 < initial.registers 106180)
    (hz : initial.indices 120090=0) (htwo : initial.indices 120092=2) :
    final.memory=initial.memory ∧
      (∀ i : ℕ,i≠114004 → final.indices i=initial.indices i) ∧
      (∀ i : ℕ,i≠114000 → i≠114001 → (i<120000 ∨ 120200 ≤ i) →
        final.registers i=initial.registers i) := by
  obtain ⟨other,ho,_,hm,_,_,_,hi,hR⟩:=threshold_correct initial hp hr hz htwo
  have hEq : other=final := Option.some.inj (ho.symm.trans he)
  subst other
  exact ⟨hm,hi,hR⟩

theorem history_from_executions {n : ℕ} {A : CMatrix n} {delta : ℝ}
    (seedProgram : Program) (p : Parameters)
    (seed normalized phase radius threshold statistics selected final : MachineState)
    (a tn tp tr ts tq td : ℕ)
    (heSeed : execute seedProgram a (initialState n A delta)=some seed)
    (heNorm : execute (NLARootSeedNormalizedProgram.normalizedSeedProgram seedProgram)
      tn (initialState n A delta)=some normalized)
    (hhNorm : Halted (NLARootSeedNormalizedProgram.normalizedSeedProgram seedProgram) normalized)
    (c : NLARootSeedNormalizedStrong.Certificate
      (NLARootSeedLiteralPrefix.literalInput n A delta) seed normalized)
    (heP : execute NLARootPhaseParametersProgram.phaseProgram tp (policyInput normalized)=some phase)
    (hP : NLARootPhaseParameters.Result (policyInput normalized) phase)
    (heR : execute NLARootPaperDyadicRadius.radiusProgram tr {phase with pc:=0}=some radius)
    (hR : NLARootPaperDyadicRadius.Result {phase with pc:=0} radius)
    (heT : execute thresholdProgram 10 {cached radius with pc:=0}=some threshold)
    (heStats : execute NLALocalIterationCandidateStatisticsProgram.statisticsProgram ts
      {threshold with pc:=0}=some statistics)
    (hStats : NLALocalIterationCandidateStatisticsData.Result {threshold with pc:=0} statistics)
    (hReady : SelectionInput n A delta p normalized {selectorReady statistics with pc:=0})
    (heSelector : execute NLAIndividualReferenceSelectorProgram.selectorProgram tq
      {selectorReady statistics with pc:=0}=some selected)
    (hhSelector : Halted NLAIndividualReferenceSelectorProgram.selectorProgram selected)
    (hSel : NLAIndividualReferenceSelectorWeightRoot.Result {selectorReady statistics with pc:=0} selected)
    (heDecision : execute decisionProgram td {selected with pc:=0}=some {final with pc:=5})
    (hMem : final.memory=selected.memory) (hReal : final.registers=selected.registers)
    (hIndex : ∀ i : ℕ,i≠120190 → final.indices i=selected.indices i)
    (hDClock : td ≤ 3) (hPClock : tp ≤ 10000*(n+1))
    (hRCount : tr=4*radius.indices 107701+16)
    (hRClock : tr ≤ 200*(normalized.indices 91010+1))
    (hSClock : ts ≤ 1000*(n+1)^2)
    (hQClock : tq ≤ 1000*((n+1)^2+(n+1)*
      (NLAIndividualReferenceSelector.depth {selectorReady statistics with pc:=0}+1))) :
    History n A delta seedProgram final tn (tn+tp+tr+ts+tq+45+td) := by
  let ready : MachineState := {selectorReady statistics with pc:=0}
  have hRM:=phase_radius_frames hP hR
  have hCacheR : (cached radius).registers 106180=radius.registers 106180 :=
    congrFun (setters_memory_reals radius).2.1 106180
  obtain ⟨hTM,hTI,hTR⟩:=threshold_actual_frames {cached radius with pc:=0} threshold heT rfl
    (by rw [hCacheR];exact hR.positive) (cache_literals radius).1 (cache_literals radius).2.2
  have hNat (i : ℕ) (hLo : 47200 ≤ i) (hSeed : i<59000 ∨ 59106 ≤ i)
      (hPhase : i<107700 ∨ 108000 ≤ i) (hStatistics : i<113600 ∨ 113700 ≤ i)
      (hArguments : i<114001 ∨ 114005 ≤ i) (hOutput : i<114010 ∨ 114017 ≤ i)
      (hPrivate : i<114100 ∨ 115000 ≤ i) (hOwn : i<120000 ∨ 120200 ≤ i) :
      final.indices i=normalized.indices i := by
    apply (hIndex i (by omega)).trans
    apply (hSel.cache.stable.metadata i ⟨by omega,hOutput,hPrivate⟩).trans
    apply (selector_frame statistics i _).trans
    · apply (hStats.indices i hLo hSeed hStatistics).trans
      apply (hTI i (by omega)).trans
      apply (cache_frame radius i (by omega) (by omega) hOwn).trans
      exact hRM.2.2 i hPhase
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
  have hReals (i : ℕ) (hLo : 67 ≤ i) (hRadius : i<106180 ∨ 106190 ≤ i)
      (hR0 : i≠114000) (hR1 : i≠114001) (hOwn : i<120000 ∨ 120200 ≤ i) :
      final.registers i=normalized.registers i := by
    exact (congrFun hReal i).trans ((hSel.cache.stable.reals i (by omega)).trans
      ((congrFun (setters_memory_reals statistics).2.2.2 i).trans
        ((hStats.registers i hLo).trans ((hTR i hR0 hR1 hOwn).trans
          ((congrFun (setters_memory_reals radius).2.1 i).trans
            ((hR.reals i hRadius).trans (congrFun hP.reals i)))))))
  have I (i : ℕ) (hi : i∈[120000,120001,120002,120003,120004,120005]) :
      final.indices i=ready.indices i := by
    apply (hIndex i _).trans (hSel.cache.stable.metadata i _)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega
    · simp only [NLAIndividualReferenceSelectorWeightData.PublicIndex]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
  have hFrontier : final.indices 31=normalized.indices 31+2*(n*n)+13*n+
      NLAIndividualReferenceSelector.depth ready := by
    rw [hIndex 31 (by decide),hSel.cache.stable.frontier,hReady.frontier,hReady.scalar.dimension]
    ring
  have hPrefix (address : ℕ) (ha : address<normalized.indices 31) : final.memory address=normalized.memory address := by
    have haReady : address<ready.indices 31 := by rw [hReady.frontier];omega
    exact (congrFun hMem address).trans
      ((hSel.cache.stable.memory address (Or.inl haReady)).trans (hReady.memory address ha))
  have hLevel : final.indices 91010=normalized.indices 91010 :=
    hNat 91010 (by decide) (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
      (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  refine ⟨seed,normalized,phase,radius,threshold,statistics,ready,selected,a,tp,tr,ts,tq,td,
    heSeed,heNorm,hhNorm,c,heP,hP,heR,hR,heT,heStats,hStats,rfl,heSelector,hhSelector,
    heDecision,hDClock,hPClock,hRCount,?_,hSClock,hQClock,hPrefix,
    (I 120000 (by decide)).trans hReady.cached_n,
    (I 120001 (by decide)).trans hReady.cached_b,
    (I 120002 (by decide)).trans hReady.cached_x,
    (I 120003 (by decide)).trans hReady.cached_w,
    (I 120004 (by decide)).trans hReady.cached_nodes,
    (I 120005 (by decide)).trans hReady.cached_frontier,hFrontier,hNat,hReals,rfl⟩
  rw [hLevel]
  exact hRClock

end NLARootLiteralFirstSelection
end
