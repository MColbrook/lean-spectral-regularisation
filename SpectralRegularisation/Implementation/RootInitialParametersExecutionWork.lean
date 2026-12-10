module

public import SpectralRegularisation.Implementation.RootInitialParametersBuildWork
public import SpectralRegularisation.Implementation.RootInitialParametersOriginalHWork

@[expose] public section

/-! Attributed reuse of the exact literal initializer endpoint. Program,
execution, full SourceData/history and uniform clock are unchanged. Only
the derived Parameters/word/original-H witnesses are appended, with zero
repeated execution or seed proof credit. No Main selection bypass. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialParameters
open DeterministicSpectralRegularisation NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

theorem exists_verified_literal_initial_parameters {q R : ℕ}
    (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q) :
    ∃ (program : Program) (K : ℝ),0 < K ∧
      ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),
        2 ≤ n → 0 < delta → delta < 1/2 → ‖A‖ ≤ 1 →
        ∃ (ticks : ℕ) (final : MachineState)
          (D : NLAResolventTrueVectors.SourceData n 1 1) (p : Parameters),
          execute program ticks (initialState n A delta)=some final ∧ Halted program final ∧
          NLALocalIterationRootGeometry.Geometry final ∧
          NLARootLiteralInitialReference.InitialHistory n q R A delta final ∧
          NLARootInitialReferenceController.SourceWords n final D ∧
          Words n delta final p ∧ Largest p ∧ D.H=H p ∧ final.indices 1=1 ∧
          final.indices 107800=NLARootInitialPhasePolicy.initialDepth n ∧
          (final.indices 91010:ℝ) ≤ NLARootGlobalExponentBudget.logBudget ((n:ℝ)/delta) ∧
          ‖D.B-A‖ < delta/3 ∧
          8*NLARootOldPoleReferenceDistance.paperG0 n delta ≤ ‖D.B.charpoly.discr‖ ∧
          (ticks:ℝ) ≤ K*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 := by
  obtain ⟨program,K,hK,hInitial⟩:=
    NLARootLiteralInitialReference.exists_verified_literal_initial_reference_with_history scheme hq
  refine ⟨program,K,hK,?_⟩
  intro n A delta hn hd hu hA
  obtain ⟨ticks,final,D,he,hh,hGeometry,hN,hWidth,hSource,hHistory,hDelta,hDepth,
    hM,hK,hL,hError,hDiscr,hClock⟩:=hInitial n A delta hn hd hu hA
  obtain ⟨p,hWords,hLargest⟩:=parameters_of_history hHistory
  exact ⟨ticks,final,D,p,he,hh,hGeometry,hHistory,hSource,hWords,hLargest,
    source_original_H hWords D hSource,hWidth,hDepth,hL,hError,hDiscr,hClock⟩

end NLARootInitialParameters
end
