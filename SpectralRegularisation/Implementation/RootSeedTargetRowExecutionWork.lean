module

public import SpectralRegularisation.Implementation.RootSeedTargetRowMeaningWork

@[expose] public section

/-! Actual complete computed target and controlled row update. All roots,
ordering, target coefficients, row executions and error bounds are produced
internally. Publishing31=35 protects the newly written H34 from later F. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTargetRowExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARootSeedKrylovWordBridge NLARootSeedRowUpdateMachine NLARootSeedTargetRowProgram
  NLARootSeedTargetRowMeaning NLARootSeedTargetRowAdvance
open scoped Matrix.Norms.L2Operator

theorem targetRowProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hData : CoefficientData initial) (H : CMatrix (initial.indices 0))
    (hH : NLARootSeedKrylov.upperHessenberg H) (hNorm : ‖H‖ ≤ 100/99)
    (hStored : matrixWords (initial.indices 0) (initial.indices 16) initial.memory=
      NLARootSeedClipping.clippedH H (initial.registers 89/128))
    (hd : 0 < initial.registers 89) (hu : initial.registers 89 ≤ 1) :
    ∃ ticks final,execute targetRowProgram ticks initial=some final ∧ Halted targetRowProgram final ∧
      final.pc=size ∧ (ticks:ℝ) ≤ timeBudget initial ∧ Result initial final := by
  have hNormTwo := NLARootSeedTargetRowSharp.source_norm H hNorm hStored hd hu
  obtain ⟨targetTicks,targetFinal,heTarget,hhTarget,hpcTarget,hClockTarget,hTarget⟩ :=
    NLARootSeedTargetPoleExecution.targetPoleProgram_correct initial hp hData (ne_of_gt hd) hNormTwo
  have hTargetCurrent := NLARootSeedComputedTargetBudget.target_pc hTarget 0
  obtain ⟨rowTicks,rowFinal,heRow,hhRow,hClockRow,hRow,_,_,_⟩ :=
    NLARootSeedComputedTargetBudget.rowUpdate_from_computed_target hData hTargetCurrent rfl H hH hNorm hStored hd hu
  let published := run advanceAssignments {rowFinal with pc:=0}
  have hAdvance := program_correct advanceAssignments {rowFinal with pc:=0} rfl
  have hAdvanceLength : advanceAssignments.length=2 := by decide
  have heAdvance : execute advanceProgram 2 {rowFinal with pc:=0}=some published := by
    simpa only [hAdvanceLength,advanceProgram] using hAdvance.1
  have hFrame := NLARootSeedTargetRowAdvance.row_advance_frame hRow rowTicks heRow
  have hWords := advance_updated rowFinal
  have hFrontier : published.indices 31=published.indices 35 := by
    exact (advance_values {rowFinal with pc:=0}).1.trans
      (advance_frame {rowFinal with pc:=0} 35 (by decide) (by decide)).symm
  have hPublished : Result initial published := post_row_result hData hTargetCurrent hRow hFrame
    hWords.2 hWords.1 (advance_h_span hRow).le hFrontier H hH hNorm hStored hd hu
  let ticks := targetTicks+1+(rowTicks+1+(2+1+0))
  have heTarget0 : execute NLARootSeedTargetPoleProgram.targetPoleProgram targetTicks {initial with pc:=0}=some targetFinal := by
    have hh : {initial with pc:=0}=initial := by cases initial;simp_all
    rw [hh]
    exact heTarget
  have hTrace : ChainExecution NLARootSeedTargetRowProgram.sources initial ticks published :=
    .cons _ _ initial targetFinal published targetTicks _ heTarget0 hhTarget
      (.cons _ _ targetFinal rowFinal published rowTicks _ heRow hhRow
        (.cons _ [] rowFinal published published 2 0 heAdvance hAdvance.2.1 (.nil published)))
  let final := {published with pc:=size}
  refine ⟨ticks,final,chain_executes hTrace hp,target_row_halted final rfl,rfl,?_,result_pc_transfer hPublished size⟩
  have hRowNat : rowTicks ≤ 500*(initial.indices 0+1)^2 := by
    simpa only [hTarget.dimension] using hClockRow
  have hRowReal : ((rowTicks+5:ℕ):ℝ) ≤ ((500*(initial.indices 0+1)^2+5:ℕ):ℝ) := by
    exact_mod_cast (show rowTicks+5 ≤ 500*(initial.indices 0+1)^2+5 by omega)
  have ht : ticks=targetTicks+(rowTicks+5) := by dsimp only [ticks];omega
  rw [ht,Nat.cast_add]
  exact add_le_add hClockTarget hRowReal

end NLARootSeedTargetRowExecution
end
