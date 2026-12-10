module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSGuardDataWork

@[expose] public section

/-! The actual REAL0 versus computed residual-square guard. Strictly
positive inputs run the constructed normalization/copyback branch; every
other input is proved to have zero actual residual squared sum. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorGSGuardExecution
open DeterministicSpectralRegularisation
open NLALocalIterationLowNumeratorCore NLALocalIterationLowNumeratorGSBodyProgram
open NLALocalIterationLowNumeratorGSGuardData

theorem choice_correct (original : MachineState) (j q : ℕ) (s : MachineState)
    (h : Core original j q s) (hj : j < original.indices 1)
    (hCurrent : s.registers 64=NLAVectorSquaredSumProgram.value (original.indices 0) 1
      (NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31)) s.memory) :
    ∃ ticks final,execute choiceProgram ticks {zeroReady s with pc:=0}=some final ∧ Halted choiceProgram final ∧
      ticks <= 138*original.indices 0+179 ∧ Core original j q final ∧ Chosen original j q (zeroReady s) final := by
  have hz : Core original j q {zeroReady s with pc:=0}:=(zero_core h).output_pc 0
  by_cases hPos : 0 < s.registers 64
  · have hPositive : 0 < NLAVectorSquaredSumProgram.value (original.indices 0) 1
        (NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31))
          ({zeroReady s with pc:=0}).memory := by
      change 0 < NLAVectorSquaredSumProgram.value (original.indices 0) 1
        (NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31)) s.memory
      rw [←hCurrent]
      exact hPos
    obtain ⟨tn,n,heN,hhN,htN,hN⟩:=NLALocalIterationLowNumeratorPositiveUpdateExecution.positiveUpdateProgram_correct
      original j q {zeroReady s with pc:=0} rfl hz hj hPositive
    have hlt : ({zeroReady s with pc:=0}).registers 82 < ({zeroReady s with pc:=0}).registers 64 := by
      simpa [zeroReady] using hPos
    have he:=NLALocalIterationLowNumeratorRealChoice.execute_true 82 64
      NLALocalIterationLowNumeratorPositiveUpdateProgram.positiveUpdateProgram skipProgram
      {zeroReady s with pc:=0} n rfl hlt tn heN hhN
    have hResult:=positive_input_pc (NLALocalIterationLowNumeratorPositiveUpdateExecution.result_output_pc hN choiceSize)
    refine ⟨tn+2,{n with pc:=choiceSize},?_,?_,?_,hResult.core,Or.inr hResult⟩
    · simpa only [choiceProgram,choiceSize] using he
    · exact NLALocalIterationLowNumeratorRealChoice.code_halted 82 64 _ _ _ rfl
    · change tn <= 138*original.indices 0+177 at htN
      omega
  · have heSkip : execute skipProgram 0 {zeroReady s with pc:=0}=some {zeroReady s with pc:=0}:=rfl
    have hhSkip : Halted skipProgram {zeroReady s with pc:=0}:=rfl
    have hlt : ¬({zeroReady s with pc:=0}).registers 82 < ({zeroReady s with pc:=0}).registers 64 := by
      simpa [zeroReady] using hPos
    have he:=NLALocalIterationLowNumeratorRealChoice.execute_false 82 64
      NLALocalIterationLowNumeratorPositiveUpdateProgram.positiveUpdateProgram skipProgram
      {zeroReady s with pc:=0} {zeroReady s with pc:=0} rfl hlt 0 heSkip hhSkip
    have hNonneg:=value_nonnegative (original.indices 0)
      (NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31)) s.memory
    have hZero : NLAVectorSquaredSumProgram.value (original.indices 0) 1
        (NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31)) s.memory=0 := by
      rw [←hCurrent] at hNonneg ⊢
      exact le_antisymm (le_of_not_gt hPos) hNonneg
    refine ⟨2,{zeroReady s with pc:=choiceSize},?_,?_,by omega,(zero_core h).output_pc choiceSize,Or.inl ⟨hZero,rfl⟩⟩
    · simpa only [choiceProgram,choiceSize] using he
    · exact NLALocalIterationLowNumeratorRealChoice.code_halted 82 64 _ _ _ rfl

end NLALocalIterationLowNumeratorGSGuardExecution
end
