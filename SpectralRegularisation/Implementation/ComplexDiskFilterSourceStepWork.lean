module

public import SpectralRegularisation.Implementation.ComplexDiskFilterReadbackWork

@[expose] public section

/-! Conditional local source-step bridge. The chain must establish its
actual returned Y/t words and the stated capture/displacement geometry.
No chain execution is assumed proved here. The frozen thirty-entry filter
then executes, halves the ordinary count and preserves the same ghost label.
The next median call still needs a separately allocated fresh four-array arena. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexDiskFilterSourceStep
open DeterministicSpectralRegularisation NLAComplexDiskFilterExecution
  NLAComplexDiskFilterMemory NLAComplexDiskFilterNormalized NLAComplexDiskFilterReadback

theorem input_count_eq_labels {α : Type*} (values : α→ℂ) (L : List α) (state : MachineState)
    (hInput : (List.range (state.indices 0)).map (inputValue state)=L.map values) :
    state.indices 0=L.length := by
  simpa only [List.length_map,List.length_range] using congrArg List.length hInput

theorem source_filter_step_in_caller {α : Type*} (values : α→ℂ) (L : List α) (i : α)
    (hi : i∈L) (z : ℂ) (eta scale R r0 : ℝ)
    (heta : 0<eta) (hScale : 1≤scale) (hR0 : 0≤R)
    (hr0 : 50*eta<r0) (hR : scale*R≤r0/100)
    (before after : Program) (stop : Instruction) (state : MachineState)
    (hpc : state.pc=before.length)
    (hInput : (List.range (state.indices 0)).map (inputValue state)=L.map values)
    (hSep : Disjoint (Set.Ico (state.indices 15) (state.indices 15+2*state.indices 0))
      (Set.Ico (state.indices 16) (state.indices 16+2*state.indices 0)))
    (hThreshold : state.registers 10=scale*R+eta/(100*scale))
    (hMove : r0/3<‖(⟨state.registers 8,state.registers 9⟩:ℂ)-NLACoordinateMedian.centre (L.map values)‖)
    (hMatch : ‖values i-z‖≤eta/(100*scale))
    (hCapture : ‖z-(⟨state.registers 8,state.registers 9⟩:ℂ)‖≤scale*R) :
    let kept:=NLAMedianDiskFilter.filterDisk values
      (⟨state.registers 8,state.registers 9⟩:ℂ) (scale*R+eta/(100*scale)) L
    ∃ q final,execute (embedProgram before normalizedProgram after stop) q state=some final ∧
      (embedProgram before normalizedProgram after stop)[final.pc]?=some stop ∧
      q≤17*state.indices 0+13 ∧
      i∈kept ∧ 0<final.indices 0 ∧ final.indices 0≤state.indices 0/2 ∧
      final.indices 0=kept.length ∧ final.indices 1=kept.length ∧
      final.indices 15=state.indices 16 ∧ final.indices 16=state.indices 15 ∧
      Words final.memory (final.indices 15) (kept.map values) ∧
      (List.range (final.indices 0)).map (inputValue final)=kept.map values ∧
      Disjoint (Set.Ico (final.indices 15) (final.indices 15+2*final.indices 0))
        (Set.Ico (final.indices 16) (final.indices 16+2*final.indices 0)) ∧
      (∀ a,a∉Set.Ico (state.indices 16) (state.indices 16+2*kept.length)→final.memory a=state.memory a) ∧
      (∀ a∈Set.Ico (state.indices 15) (state.indices 15+2*state.indices 0),final.memory a=state.memory a) ∧
      (∀ r,20≤r→final.indices r=state.indices r) ∧
      (∀ r,8≤r→final.registers r=state.registers r) := by
  dsimp only
  have hCount:=input_count_eq_labels values L state hInput
  obtain ⟨hKeep,hHalf⟩:=NLAMedianDiskFilter.source_filter_step values L i hi z
    (⟨state.registers 8,state.registers 9⟩:ℂ) eta scale R r0 heta hScale hR0 hr0 hR
    hMove hMatch hCapture
  obtain ⟨q,final,he,hStop,hq,h0,h1,h15,h16,hWords,hNext,hSepF,hOutside,hOriginal,hNat,hReal⟩:=
    normalizedProgram_next_model_in_caller before after stop state hpc values L hInput hSep
  rw [hThreshold] at h0 h1 hWords hNext hOutside
  refine ⟨q,final,he,hStop,hq,hKeep,?_,?_,h0,h1,h15,h16,hWords,hNext,hSepF,
    hOutside,hOriginal,hNat,hReal⟩
  · rw [h0]
    exact List.length_pos_of_mem hKeep
  · rw [h0,hCount]
    exact hHalf

end NLAComplexDiskFilterSourceStep
end
