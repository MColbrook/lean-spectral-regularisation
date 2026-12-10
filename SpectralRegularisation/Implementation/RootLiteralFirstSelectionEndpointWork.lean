module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionHistoryWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionResultWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionClockWork

@[expose] public section

/-! The manuscript's original first selection, from its literal input.
Every seed, parameter, dyadic radius, exact statistic, nearest-gap scan,
weight, priority decision and history witness is internally produced.
The code returns at dispatch and performs no selected update or old-pole
perturbation. Its quadratic Euclidean scan is an honest reference baseline,
not the missing accelerated nearest-l1 batch implementation. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootCubicMainLogRate
open scoped Matrix.Norms.L2Operator

theorem exists_verified_literal_first_selection :
    ∃ (seedProgram code : Program) (K : ℝ),code=program seedProgram ∧ 0<K ∧
      ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),
        2 ≤ n → 0 < delta → delta < 1/2 → ‖A‖ ≤ 1 →
        ∃ (ticks normalizedTicks : ℕ) (final : MachineState) (p : NLARootLocalStagePotential.Parameters),
          execute code ticks (initialState n A delta)=some final ∧ Halted code final ∧
          Result n A delta seedProgram p final ∧
          History n A delta seedProgram final normalizedTicks ticks ∧
          ticks ≤ normalizedTicks+extraClock n p.L ∧
          (ticks:ℝ) ≤ K*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 := by
  obtain ⟨seedProgram,K,hK,hSeed⟩:=NLARootSeedNormalizedStrong.exists_verified_strong_normalized_seed
  refine ⟨seedProgram,program seedProgram,K+mainLogCoefficient 6000000 12,rfl,?_,?_⟩
  · have hp:=main_log_coefficient_positive 6000000 12 (by norm_num)
    linarith
  intro n A delta hn hd hu hA
  have hu1 : delta ≤ 1 := by linarith only [hu]
  obtain ⟨a,b,seed,normalized,heSeed,hhSeed,heNorm,hhNorm,_,c,_,hNormClock⟩:=hSeed n A delta hn hd hu hA
  let tn : ℕ:=a+1+(b+1+0)
  obtain ⟨tp,tr,phase,radius,heP,hhP,hPClock,hP,heR,hhR,hR,hRCount,hRClock,_⟩:=
    phase_radius_correct hn hd hu c
  obtain ⟨p,threshold,heT,hhT,hThreshold,hLargest⟩:=threshold_from_radius hn hd hu c hP hR
  obtain ⟨ts,statistics,heStats,hhStats,hStats,hSClock,hReady⟩:=statistics_selector_input hThreshold
  let ready : MachineState:={selectorReady statistics with pc:=0}
  have hSources : NLAIndividualReferenceSelectorFrontData.SourcesBefore ready := by
    refine ⟨?_,?_,?_⟩
    · rw [hReady.selector_nodes,hReady.scalar.dimension]
      exact hReady.reference.nodes_span
    · rw [hReady.selector_alpha,hReady.scalar.dimension]
      exact hReady.statistics_spans.1
    · rw [hReady.selector_beta,hReady.scalar.dimension]
      exact hReady.statistics_spans.2.1
  obtain ⟨tq,selected,heQ,hhQ,hQClock,hSel⟩:=NLAIndividualReferenceSelectorRoot.program_correct ready rfl
    (by rw [hReady.scalar.dimension];exact hn) hSources
  have hReadyN : ready.indices 0=n := hReady.scalar.dimension
  have hReadyDepth : NLAIndividualReferenceSelector.depth ready ≤ 2048*n*p.L+2 := hReady.depth_bound
  have hQClockN : tq ≤ 1000*((n+1)^2+(n+1)*(NLAIndividualReferenceSelector.depth ready+1)) := by
    rw [hReadyN] at hQClock
    exact hQClock
  have hZero : selected.indices 120090=0 :=
    (hSel.cache.stable.metadata 120090 ⟨by decide,Or.inr (by decide),Or.inr (by decide)⟩).trans hReady.zero
  have hOne : selected.indices 120091=1 :=
    (hSel.cache.stable.metadata 120091 ⟨by decide,Or.inr (by decide),Or.inr (by decide)⟩).trans hReady.one
  have hTwo : selected.indices 120092=2 :=
    (hSel.cache.stable.metadata 120092 ⟨by decide,Or.inr (by decide),Or.inr (by decide)⟩).trans hReady.two
  obtain ⟨td,dispatched,heD,hhD,hDClock,hMem,hReal,hDecision,hIndex⟩:=
    decision_correct {selected with pc:=0} rfl hZero hOne hTwo
  let final : MachineState:={dispatched with pc:=size seedProgram}
  have hDpc:=decision_halted_pc dispatched hhD
  have hFinalReset : {final with pc:=5}=dispatched := by
    change {dispatched with pc:=5}=dispatched
    rw [←hDpc]
  have heD' : execute decisionProgram td {selected with pc:=0}=some {final with pc:=5} := by
    rw [hFinalReset]
    exact heD
  have hHistory : History n A delta seedProgram final tn (tn+tp+tr+ts+tq+45+td) :=
    history_from_executions seedProgram p seed normalized phase radius threshold statistics selected final
      a tn tp tr ts tq td heSeed heNorm hhNorm c heP hP heR hR heT heStats hStats hReady heQ hhQ hSel
      heD' hMem hReal hIndex hDClock hPClock hRCount hRClock hSClock
      hQClockN
  have hResult : Result n A delta seedProgram p final := result_of_pipeline hReady hSel
    hMem hReal hIndex hDecision hLargest ⟨tn,tn+tp+tr+ts+tq+45+td,hHistory⟩
  have he : execute (program seedProgram) (tn+tp+tr+ts+tq+45+td) (initialState n A delta)=some final :=
    ten_stage_execution seedProgram (initialState n A delta) normalized phase radius threshold statistics selected dispatched
      tn tp tr ts tq td rfl heNorm hhNorm heP hhP heR hhR heT hhT heStats hhStats heQ hhQ heD hhD
  have hL : p.L=normalized.indices 91010 := hThreshold.parameters.2.2.2.1.trans
    (hThreshold.scalar.level.trans (strong_scalar_fields c).2.2.symm)
  have hRBound : tr ≤ 200*(p.L+1) := by rw [hL];exact hRClock
  have hQBound : tq ≤ 1000*((n+1)^2+(n+1)*(2048*n*p.L+3)) := by
    apply hQClockN.trans
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    have hd:=hReadyDepth
    omega
  have hTotal : tn+tp+tr+ts+tq+45+td ≤ tn+extraClock n p.L := by
    unfold extraClock
    omega
  have hLogL : (p.L:ℝ) ≤ NLARootGlobalExponentBudget.logBudget ((n:ℝ)/delta) := by
    rw [hL,(strong_scalar_fields c).2.2]
    exact NLARootSeedOriginalLog.counter_le_logBudget n delta hn hd hu1
  refine ⟨tn+tp+tr+ts+tq+45+td,tn,final,p,he,program_halted seedProgram final rfl,
    hResult,hHistory,hTotal,?_⟩
  exact combined_first_selection_clock K n p.L tn (tn+tp+tr+ts+tq+45+td) delta hn hd hu1 hLogL
    hNormClock hTotal

end NLARootLiteralFirstSelection
end
