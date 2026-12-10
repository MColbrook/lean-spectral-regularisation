module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionCacheWork

@[expose] public section

/-! The actual ten-stage charged compiler join. All dynamic executions
are concrete stage traces later constructed by the literal endpoint.
This attributed reuse of ChainExecution counts all ten transfers and
all fifteen cache/seven setter/ten threshold/three policy instructions. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler

theorem program_halted (seedProgram : Program) (s : MachineState) (hp : s.pc=size seedProgram) :
    Halted (program seedProgram) s := by
  have hLength : (chainCode (sources seedProgram) 0 (size seedProgram)).length=size seedProgram :=
    chainCode_length _ _ _
  have h:=instruction_at_prefix (chainCode (sources seedProgram) 0 (size seedProgram)) [] .halt
  rw [hLength] at h
  simpa only [Halted,program,hp] using h

theorem ten_stage_execution (seedProgram : Program)
    (initial normalized phase radius threshold statistics selected dispatched : MachineState)
    (tn tp tr ts tq td : ℕ) (hp : initial.pc=0)
    (hn : execute (NLARootSeedNormalizedProgram.normalizedSeedProgram seedProgram) tn initial=some normalized)
    (hnH : Halted (NLARootSeedNormalizedProgram.normalizedSeedProgram seedProgram) normalized)
    (hphase : execute NLARootPhaseParametersProgram.phaseProgram tp
      {NLARootInitialPhasePolicy.policyState {normalized with pc:=0} with pc:=0}=some phase)
    (hphaseH : Halted NLARootPhaseParametersProgram.phaseProgram phase)
    (hradius : execute NLARootPaperDyadicRadius.radiusProgram tr {phase with pc:=0}=some radius)
    (hradiusH : Halted NLARootPaperDyadicRadius.radiusProgram radius)
    (hthreshold : execute thresholdProgram 10 {cached radius with pc:=0}=some threshold)
    (hthresholdH : Halted thresholdProgram threshold)
    (hstatistics : execute NLALocalIterationCandidateStatisticsProgram.statisticsProgram ts
      {threshold with pc:=0}=some statistics)
    (hstatisticsH : Halted NLALocalIterationCandidateStatisticsProgram.statisticsProgram statistics)
    (hselector : execute NLAIndividualReferenceSelectorProgram.selectorProgram tq
      {selectorReady statistics with pc:=0}=some selected)
    (hselectorH : Halted NLAIndividualReferenceSelectorProgram.selectorProgram selected)
    (hdecision : execute decisionProgram td {selected with pc:=0}=some dispatched)
    (hdecisionH : Halted decisionProgram dispatched) :
    execute (program seedProgram) (tn+tp+tr+ts+tq+45+td) initial=
      some {dispatched with pc:=size seedProgram} := by
  have hReset : {initial with pc:=0}=initial := by rw [←hp]
  have hNorm : execute (NLARootSeedNormalizedProgram.normalizedSeedProgram seedProgram) tn
      {initial with pc:=0}=some normalized := by rw [hReset];exact hn
  have hPolicy:=NLARootInitialPhasePolicy.policy_correct {normalized with pc:=0} rfl
  have hCache:=cache_executes radius
  have hSetters:=selector_executes statistics
  have t9 : ChainExecution [decisionProgram] selected (td+1+0) dispatched :=
    .cons _ [] selected dispatched dispatched td 0 hdecision hdecisionH (.nil dispatched)
  have t8 : ChainExecution [NLAIndividualReferenceSelectorProgram.selectorProgram,decisionProgram]
      (selectorReady statistics) (tq+1+(td+1+0)) dispatched :=
    .cons _ _ (selectorReady statistics) selected dispatched tq _ hselector hselectorH t9
  have t7 : ChainExecution [NLANaturalIndexCode.program selectorAssignments,
      NLAIndividualReferenceSelectorProgram.selectorProgram,decisionProgram]
      statistics (7+1+(tq+1+(td+1+0))) dispatched :=
    .cons _ _ statistics (selectorReady statistics) dispatched 7 _ hSetters.1 hSetters.2 t8
  have t6 : ChainExecution [NLALocalIterationCandidateStatisticsProgram.statisticsProgram,
      NLANaturalIndexCode.program selectorAssignments,NLAIndividualReferenceSelectorProgram.selectorProgram,
      decisionProgram] threshold (ts+1+(7+1+(tq+1+(td+1+0)))) dispatched :=
    .cons _ _ threshold statistics dispatched ts _ hstatistics hstatisticsH t7
  have t5 : ChainExecution [thresholdProgram,NLALocalIterationCandidateStatisticsProgram.statisticsProgram,
      NLANaturalIndexCode.program selectorAssignments,NLAIndividualReferenceSelectorProgram.selectorProgram,
      decisionProgram] (cached radius) (10+1+(ts+1+(7+1+(tq+1+(td+1+0))))) dispatched :=
    .cons _ _ (cached radius) threshold dispatched 10 _ hthreshold hthresholdH t6
  have t4 : ChainExecution [NLANaturalIndexCode.program cacheAssignments,thresholdProgram,
      NLALocalIterationCandidateStatisticsProgram.statisticsProgram,NLANaturalIndexCode.program selectorAssignments,
      NLAIndividualReferenceSelectorProgram.selectorProgram,decisionProgram]
      radius (15+1+(10+1+(ts+1+(7+1+(tq+1+(td+1+0)))))) dispatched :=
    .cons _ _ radius (cached radius) dispatched 15 _ hCache.1 hCache.2 t5
  have t3 : ChainExecution [NLARootPaperDyadicRadius.radiusProgram,NLANaturalIndexCode.program cacheAssignments,
      thresholdProgram,NLALocalIterationCandidateStatisticsProgram.statisticsProgram,
      NLANaturalIndexCode.program selectorAssignments,NLAIndividualReferenceSelectorProgram.selectorProgram,
      decisionProgram] phase (tr+1+(15+1+(10+1+(ts+1+(7+1+(tq+1+(td+1+0))))))) dispatched :=
    .cons _ _ phase radius dispatched tr _ hradius hradiusH t4
  have t2 : ChainExecution [NLARootPhaseParametersProgram.phaseProgram,NLARootPaperDyadicRadius.radiusProgram,
      NLANaturalIndexCode.program cacheAssignments,thresholdProgram,
      NLALocalIterationCandidateStatisticsProgram.statisticsProgram,NLANaturalIndexCode.program selectorAssignments,
      NLAIndividualReferenceSelectorProgram.selectorProgram,decisionProgram]
      (NLARootInitialPhasePolicy.policyState {normalized with pc:=0})
      (tp+1+(tr+1+(15+1+(10+1+(ts+1+(7+1+(tq+1+(td+1+0)))))))) dispatched :=
    .cons _ _ _ phase dispatched tp _ hphase hphaseH t3
  have t1 : ChainExecution [NLARootInitialPhasePolicy.policyProgram,NLARootPhaseParametersProgram.phaseProgram,
      NLARootPaperDyadicRadius.radiusProgram,NLANaturalIndexCode.program cacheAssignments,thresholdProgram,
      NLALocalIterationCandidateStatisticsProgram.statisticsProgram,NLANaturalIndexCode.program selectorAssignments,
      NLAIndividualReferenceSelectorProgram.selectorProgram,decisionProgram] normalized
      (3+1+(tp+1+(tr+1+(15+1+(10+1+(ts+1+(7+1+(tq+1+(td+1+0))))))))) dispatched :=
    .cons _ _ normalized _ dispatched 3 _ hPolicy.1 hPolicy.2.1 t2
  have t0 : ChainExecution (sources seedProgram) initial
      (tn+1+(3+1+(tp+1+(tr+1+(15+1+(10+1+(ts+1+(7+1+(tq+1+(td+1+0)))))))))) dispatched :=
    .cons _ _ initial normalized dispatched tn _ hNorm hnH t1
  have he:=NLARootChargedChainEndpoint.chain_executes (sources seedProgram) (size seedProgram)
    (by simp [sources]) initial dispatched _ hp t0
  have hTime : tn+1+(3+1+(tp+1+(tr+1+(15+1+(10+1+(ts+1+(7+1+(tq+1+(td+1+0)))))))))=
      tn+tp+tr+ts+tq+45+td := by omega
  rw [hTime] at he
  exact he

end NLARootLiteralFirstSelection
end
