module

public import SpectralRegularisation.Implementation.RootSeedPrefixTargetTransferWork
public import SpectralRegularisation.Implementation.RootSeedPrefixBudgetWork

@[expose] public section

/-! Actual coefficient allocation followed by the complete actual target
and row program. The initialized theorem derives coefficient/clipping data
from the original matrix input; none is provided by its caller. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixCoefficientTarget
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootSeedKrylovWordBridge NLARootSeedRowUpdateMachine NLARootSeedPrefixProgram
  NLARootSeedPrefixTargetData NLARootSeedPrefixReductionData NLARootSeedPrefixReductionAllocation
open scoped Matrix.Norms.L2Operator

structure Result (q R : ℕ) (initial coefficient current : MachineState) : Prop where
  coefficient_output : NLARootSeedCoefficientAllocatedMachine.Output q R initial coefficient
  target : NLARootSeedPrefixTargetData.Data coefficient current
  reduction : NLARootSeedPrefixReductionData.Data (initial.indices 0) (initial.indices 15)
    (current.indices 16) (current.indices 17) (current.indices 18) (current.indices 23)
    initial.memory current.memory (initial.registers 89)
  source_norm : ‖matrixWords (initial.indices 0) (current.indices 16) current.memory‖ ≤ 2
  coefficient_norm : ‖matrixWords (initial.indices 0) (coefficient.indices 16) coefficient.memory‖ ≤ 2
  spans : current.indices 16+2*(initial.indices 0*initial.indices 0) ≤ current.indices 31 ∧
    current.indices 17+2*(initial.indices 0*initial.indices 0) ≤ current.indices 31 ∧
    current.indices 18+2*(initial.indices 0*initial.indices 0) ≤ current.indices 31 ∧
    current.indices 23+2*(initial.indices 0*initial.indices 0) ≤ current.indices 31

theorem coefficient_target_correct (q R : ℕ) (C : ℝ) (code : Program) (hSpec : CoefficientSpec q R C code)
    (initial : MachineState) (hp : initial.pc=0) (hn : 2 ≤ initial.indices 0)
    (hd : 0 < initial.registers 89) (hu : initial.registers 89 ≤ 1)
    (hA : ‖NLARootSeedInitializedMachine.inputMatrix initial‖ ≤ 1) :
    ∃ ticks coefficient final,ChainExecution [code,NLARootSeedTargetRowProgram.targetRowProgram]
        initial ticks final ∧
      (ticks:ℝ) ≤ C*((initial.indices 0+1:ℕ):ℝ)^3+
        NLARootSeedTargetRowProgram.timeBudget (budgetInput q R initial)+2 ∧ Result q R initial coefficient final := by
  obtain ⟨coefficientTicks,coefficient,heCoefficient,hhCoefficient,hClockCoefficient,hCoefficient,hData⟩ :=
    hSpec initial hp hn hd
  have hDelta := hCoefficient.reals 89 (by decide)
  obtain ⟨pre,hPre,hPreNorm,hPreStored⟩ := NLARootSeedAllocatedClippingData.allocated_clipping_data hCoefficient hn hA
  have hStored : matrixWords (coefficient.indices 0) (coefficient.indices 16) coefficient.memory=
      NLARootSeedClipping.clippedH pre (coefficient.registers 89/128) := by
    simpa only [hDelta] using hPreStored
  obtain ⟨targetTicks,final,heTarget,hhTarget,_,hClockTarget,hTarget⟩ :=
    NLARootSeedTargetRowExecution.targetRowProgram_correct {coefficient with pc:=0} rfl
      (NLARootSeedRootJitterExecution.coefficient_data_pc hData 0) pre hPre hPreNorm hStored
      (by simpa only [hDelta] using hd) (by simpa only [hDelta] using hu)
  have hTargetData : NLARootSeedPrefixTargetData.Data coefficient final := by
    have hh := of_target_row hTarget
    exact ⟨hh.dimension,hh.cachedDimension,hh.level,hh.precision,hh.savedDelta,hh.metadata,
      hh.coefficient_data,hh.h_end,hh.f_end,hh.nodes_end,hh.frontier,hh.memory_prefix,hh.monic,hh.degree,
      hh.coefficients,hh.node_norm,hh.node_strictMono,hh.node_injective,hh.assigned,hh.row_error⟩
  have hReduction := coefficient_reduction_data hCoefficient hn hd
  have hSpans := coefficient_reduction_spans hCoefficient hn
  have hm (base : ℕ) (hBase : base+2*(initial.indices 0*initial.indices 0) ≤ coefficient.indices 31) :
      matrixWords (initial.indices 0) base final.memory=matrixWords (initial.indices 0) base coefficient.memory :=
    NLARootSeedInverseMachine.matrix_below _ _ _ coefficient final hBase hTargetData.memory_prefix
  have h16 := hTargetData.metadata 16 (by decide) (by decide)
  have h17 := hTargetData.metadata 17 (by decide) (by decide)
  have h18 := hTargetData.metadata 18 (by decide) (by decide)
  have h23 := hTargetData.metadata 23 (by decide) (by decide)
  have hFinalReduction : NLARootSeedPrefixReductionData.Data (initial.indices 0) (initial.indices 15)
      (final.indices 16) (final.indices 17) (final.indices 18) (final.indices 23)
      initial.memory final.memory (initial.registers 89) := by
    rw [h16,h17,h18,h23]
    exact data_memory_transfer hReduction (hm _ hSpans.1) (hm _ hSpans.2.1) (hm _ hSpans.2.2.1) (hm _ hSpans.2.2.2)
  have hFinalSpans : final.indices 16+2*(initial.indices 0*initial.indices 0) ≤ final.indices 31 ∧
      final.indices 17+2*(initial.indices 0*initial.indices 0) ≤ final.indices 31 ∧
      final.indices 18+2*(initial.indices 0*initial.indices 0) ≤ final.indices 31 ∧
      final.indices 23+2*(initial.indices 0*initial.indices 0) ≤ final.indices 31 := by
    rw [h16,h17,h18,h23]
    exact ⟨hSpans.1.trans hTargetData.frontier,hSpans.2.1.trans hTargetData.frontier,
      hSpans.2.2.1.trans hTargetData.frontier,hSpans.2.2.2.trans hTargetData.frontier⟩
  have hSourceNorm : ‖matrixWords (initial.indices 0) (final.indices 16) final.memory‖ ≤ 2 := by
    rw [h16,hm _ hSpans.1,←hCoefficient.count]
    exact NLARootSeedTargetRowSharp.source_norm pre hPreNorm hStored
      (by simpa only [hDelta] using hd) (by simpa only [hDelta] using hu)
  have hCoefficientNorm : ‖matrixWords (initial.indices 0) (coefficient.indices 16) coefficient.memory‖ ≤ 2 := by
    rw [←hCoefficient.count]
    exact NLARootSeedTargetRowSharp.source_norm pre hPreNorm hStored
      (by simpa only [hDelta] using hd) (by simpa only [hDelta] using hu)
  have heCoefficient0 : execute code coefficientTicks {initial with pc:=0}=some coefficient := by
    have h : {initial with pc:=0}=initial := by cases initial;simp_all
    rw [h];exact heCoefficient
  have hBudget : NLARootSeedTargetRowProgram.timeBudget {coefficient with pc:=0}=
      NLARootSeedTargetRowProgram.timeBudget (budgetInput q R initial) := by
    exact (NLARootSeedPrefixBudget.target_budget_congr _ coefficient rfl rfl rfl).trans
      (NLARootSeedPrefixBudget.coefficient_target_budget hCoefficient)
  refine ⟨coefficientTicks+1+(targetTicks+1+0),coefficient,final,?_,?_,
    ⟨hCoefficient,hTargetData,hFinalReduction,hSourceNorm,hCoefficientNorm,hFinalSpans⟩⟩
  · exact .cons _ _ initial coefficient final coefficientTicks _ heCoefficient0 hhCoefficient
      (.cons _ [] coefficient final final targetTicks 0 heTarget hhTarget (.nil final))
  · rw [hBudget] at hClockTarget
    push_cast at hClockCoefficient ⊢
    linarith

end NLARootSeedPrefixCoefficientTarget
end
