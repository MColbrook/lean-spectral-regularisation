module

public import SpectralRegularisation.Implementation.LargeAnnulusOuterCallsWork
public import SpectralRegularisation.Implementation.ComplexMedianFilterExecutionWork
public import SpectralRegularisation.Implementation.ComplexDiskFilterSourceStepWork

@[expose] public section

/-! The existing exact stored-word conversions are reused from
NLAComplexMedianFilterExecution, with zero repeated proof credit. The actual
filter call includes its charged return and retains the same logical label.
The caller will derive the geometric premises from its executed annulus. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusOuterFilterCalls
open DeterministicSpectralRegularisation NLALargeAnnulusOuterProgram
  NLAComplexProjectionMemory NLAComplexDiskFilterExecution NLAComplexDiskFilterMemory

theorem input_model_of_reads (s : MachineState) (xs : List ℂ)
    (hN : s.indices 0=xs.length) (hRead : ReadsComplex s.memory (s.indices 15) xs) :
    (List.range (s.indices 0)).map (inputValue s)=xs :=
  NLAComplexDiskFilterReadback.input_model_of_words s xs hN
    (NLAComplexMedianFilterExecution.words_of_readsComplex _ _ _ hRead)

theorem filter_call {α : Type*} (radix : ℕ) (values : α → ℂ) (labels : List α)
    (i : α) (hi : i ∈ labels) (z : ℂ) (eta scale R r0 : ℝ)
    (heta : 0 < eta) (hScale : 1 ≤ scale) (hR0 : 0 ≤ R)
    (hr0 : 50*eta < r0) (hR : scale*R ≤ r0/100)
    (initial : MachineState) (hpc : initial.pc=address radix 11)
    (hInput : (List.range (initial.indices 0)).map (inputValue initial)=labels.map values)
    (hSep : Disjoint (Set.Ico (initial.indices 15) (initial.indices 15+2*initial.indices 0))
      (Set.Ico (initial.indices 16) (initial.indices 16+2*initial.indices 0)))
    (hThreshold : initial.registers 10=scale*R+eta/(100*scale))
    (hMove : r0/3 < ‖(⟨initial.registers 8,initial.registers 9⟩ : ℂ)-
      NLACoordinateMedian.centre (labels.map values)‖)
    (hMatch : ‖values i-z‖ ≤ eta/(100*scale))
    (hCapture : ‖z-(⟨initial.registers 8,initial.registers 9⟩ : ℂ)‖ ≤ scale*R) :
    let kept:=NLAMedianDiskFilter.filterDisk values
      (⟨initial.registers 8,initial.registers 9⟩ : ℂ) (scale*R+eta/(100*scale)) labels
    ∃ ticks final,execute (outerProgram radix) ticks initial=some final ∧
      final.pc=address radix 12 ∧ ticks ≤ 17*initial.indices 0+14 ∧
      i ∈ kept ∧ 0 < final.indices 0 ∧ final.indices 0 ≤ initial.indices 0/2 ∧
      final.indices 0=kept.length ∧ final.indices 1=kept.length ∧
      final.indices 15=initial.indices 16 ∧ final.indices 16=initial.indices 15 ∧
      Words final.memory (final.indices 15) (kept.map values) ∧
      ReadsComplex final.memory (final.indices 15) (kept.map values) ∧
      (List.range (final.indices 0)).map (inputValue final)=kept.map values ∧
      (∀ x,x ∉ Set.Ico (initial.indices 16) (initial.indices 16+2*kept.length) →
        final.memory x=initial.memory x) ∧
      (∀ j,20 ≤ j → final.indices j=initial.indices j) ∧
      (∀ j,8 ≤ j → final.registers j=initial.registers j) := by
  dsimp only
  have hProgram:=program_at_call radix 11 NLAComplexDiskFilterNormalized.normalizedProgram
    (by decide) rfl
  obtain ⟨ticks,result,hExec,hFetch,hTime,hKeep,hPos,hHalf,h0,h1,h15,h16,
    hWords,hModel,_,hMemory,_,hIndex,hReals⟩:=
    NLAComplexDiskFilterSourceStep.source_filter_step_in_caller values labels i hi z
      eta scale R r0 heta hScale hR0 hr0 hR (beforeBlocks radix 11) (afterBlocks radix 11)
      (returnInstruction radix 11) initial (by rw [beforeBlocks_length radix 11 (by decide)];exact hpc)
      hInput hSep hThreshold hMove hMatch hCapture
  rw [←hProgram] at hExec hFetch
  have hReturn : execute (outerProgram radix) 1 result=some (returned radix 11 result) := by
    simp [execute,step,hFetch,returnInstruction,returned,nextAddress]
  have hAll : execute (outerProgram radix) (ticks+1) initial=some (returned radix 11 result) := by
    rw [execute_add,hExec,Option.bind_some]
    exact hReturn
  exact ⟨ticks+1,returned radix 11 result,hAll,
    returned_linear radix 11 result (by decide) (by decide),(by omega),hKeep,hPos,hHalf,
    h0,h1,h15,h16,hWords,NLAComplexMedianFilterExecution.readsComplex_of_words _ _ _ hWords,
    hModel,hMemory,hIndex,hReals⟩

end NLALargeAnnulusOuterFilterCalls
end
