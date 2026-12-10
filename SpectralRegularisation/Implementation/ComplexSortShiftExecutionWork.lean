module

public import SpectralRegularisation.Implementation.ComplexSortShiftCopyWork

@[expose] public section

/-! Actual copy, restore, sort, and shift execution. Intermediate states
are constructed as witnesses by the checked kernels, never supplied as input. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexSortShiftExecution
open DeterministicSpectralRegularisation NLAComplexSortShiftProgram NLAComplexSortShiftCopy
  NLAComplexSelectionMemory

structure Stages (initial start sorted final : MachineState) : Prop where
  dimension : start.indices 0=initial.indices 0
  metadata : ∀ i,7 ≤ i → i < 96900 → start.indices i=initial.indices i
  words : ∀ j < initial.indices 96000,word start.memory (initial.indices 96002) j=
    word initial.memory (initial.indices 96001) j
  memory_frame : ∀ x,x < initial.indices 96002 ∨
    initial.indices 96002+2*initial.indices 96000 ≤ x → start.memory x=initial.memory x
  step : start.registers 190=initial.registers 190
  sort_result : NLAComplexSelectionExecution.Result start sorted
  shift_result : NLAComplexShiftExecution.Result {sorted with pc:=54} final

theorem actual_stages (initial : MachineState) (hp : initial.pc=0)
    (hcopy : initial.indices 96001+2*initial.indices 96000 ≤ initial.indices 96002 ∨
      initial.indices 96002+2*initial.indices 96000 ≤ initial.indices 96001)
    (hshift : initial.indices 96002+2*initial.indices 96000 ≤ initial.indices 96003 ∨
      initial.indices 96003+2*initial.indices 96000 ≤ initial.indices 96002) :
    ∃ ticks final start sorted,execute fullProgram ticks initial=some final ∧
      Halted fullProgram final ∧ final.pc=73 ∧
      ticks ≤ 8*(initial.indices 96000)^2+44*initial.indices 96000+31 ∧
      Stages initial start sorted final := by
  have he0:=setup_execute initial hp
  obtain ⟨ct,copied,heCopy,hcpc,hw,hm,hi,hr,hct⟩:=copy_phase_correct (setupState initial) rfl
    (by simp [setupState,Nat.mul_comm]) (by simp [setupState]) (by simp [setupState])
    (by simpa [setupState] using hcopy)
  have heRestore:=restore_execute copied hcpc
  obtain ⟨hDim,hMeta⟩:=restored_indices initial copied hi
  have hStartN : (restored copied).indices 96000=initial.indices 96000 :=
    hMeta _ (by omega) (by omega)
  have hStartBase : (restored copied).indices 96002=initial.indices 96002 :=
    hMeta _ (by omega) (by omega)
  obtain ⟨st,sorted,heSort,hsFetch,hspc,hst,hSort⟩:=
    NLAComplexSelectionExecution.sortProgram_in_caller sortPrefix shiftCode (.copy 0 0 54)
      (restored copied) (by rw [sortPrefix_length];rfl)
  rw [←as_sort] at heSort
  have hs53 : sorted.pc=53 := by rw [sortPrefix_length] at hspc;exact hspc
  have heReturn:=sort_return_execute sorted hs53
  have hSortedMeta (i : ℕ) (hl : 7 ≤ i) (hh : i < 96900) : sorted.indices i=initial.indices i :=
    (hSort.index_frame i (Or.inl (by omega))).trans (hMeta i hl hh)
  have hSortedN : sorted.indices 96000=initial.indices 96000 := hSortedMeta _ (by omega) (by omega)
  have hSortedBase : sorted.indices 96002=initial.indices 96002 := hSortedMeta _ (by omega) (by omega)
  have hSortedOut : sorted.indices 96003=initial.indices 96003 := hSortedMeta _ (by omega) (by omega)
  obtain ⟨final,heShift,hfFetch,hfpc,hShift⟩:=
    NLAComplexShiftExecution.shiftProgram_in_caller shiftPrefix [] .halt {sorted with pc:=54}
      (by rw [shiftPrefix_length])
      (by simpa only [hSortedN,hSortedBase,hSortedOut] using hshift)
  rw [←as_shift] at heShift
  change execute fullProgram (12*sorted.indices 96000+8) {sorted with pc:=54}=some final at heShift
  rw [hSortedN] at heShift
  have hf73 : final.pc=73 := by rw [shiftPrefix_length] at hfpc;exact hfpc
  have he1:=NLAScalarTrialSelector.execute_trans fullProgram 8 ct initial (setupState initial) copied he0 heCopy
  have he2:=NLAScalarTrialSelector.execute_trans fullProgram _ 3 initial copied (restored copied) he1 heRestore
  have he3:=NLAScalarTrialSelector.execute_trans fullProgram _ st initial (restored copied) sorted he2 heSort
  have he4:=NLAScalarTrialSelector.execute_trans fullProgram _ 1 initial sorted {sorted with pc:=54} he3 heReturn
  have heAll:=NLAScalarTrialSelector.execute_trans fullProgram _ _ initial {sorted with pc:=54} final he4 heShift
  refine ⟨8+ct+3+st+1+(12*initial.indices 96000+8),final,restored copied,sorted,
    heAll,full_halted final hf73,hf73,?_,?_⟩
  · simp [setupState] at hct
    rw [hStartN] at hst
    nlinarith
  · refine ⟨hDim,hMeta,?_,?_,?_,hSort,hShift⟩
    · intro j hj
      have hh:=hw j (by simpa [setupState] using hj)
      simpa [setupState,restored] using hh
    · intro x hx
      have hh:=hm x (by simpa [setupState] using hx)
      simpa [setupState,restored] using hh
    · simpa [setupState,restored] using hr 190 (by omega)

end NLAComplexSortShiftExecution
end
