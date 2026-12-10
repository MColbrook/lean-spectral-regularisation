module

public import SpectralRegularisation.Implementation.ComplexSortShiftProgramWork

@[expose] public section

/-! Reuse of the existing exact word copier in the actual composed program.
The old copy proof and real-register frame theorem receive zero repeated credit. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexSortShiftCopy
open DeterministicSpectralRegularisation NLAComplexSortShiftProgram NLAComplexSelectionMemory

theorem copy_halted_pc (s : MachineState) (hh : Halted copyWordsProgram s) : s.pc=11 := by
  have hb : s.pc < 12 := by
    have ht:=(List.getElem?_eq_some_iff.mp hh).1
    simpa only [copyWordsProgram_length] using ht
  interval_cases hp : s.pc <;> simp_all [Halted,copyWordsProgram]

theorem copy_real_writes : NLARealRegisterFrames.programRealWritesBelow copyWordsProgram 9 := by
  unfold NLARealRegisterFrames.programRealWritesBelow
  decide

theorem copy_phase_correct (s : MachineState) (hp : s.pc=8)
    (hn : s.indices 0=2*s.indices 96000)
    (hs : s.indices 15=s.indices 96001) (hd : s.indices 16=s.indices 96002)
    (hsep : s.indices 96001+2*s.indices 96000 ≤ s.indices 96002 ∨
      s.indices 96002+2*s.indices 96000 ≤ s.indices 96001) :
    ∃ ticks final,execute fullProgram ticks s=some final ∧ final.pc=19 ∧
      (∀ j < s.indices 96000,word final.memory (s.indices 96002) j=
        word s.memory (s.indices 96001) j) ∧
      (∀ x,x < s.indices 96002 ∨ s.indices 96002+2*s.indices 96000 ≤ x →
        final.memory x=s.memory x) ∧
      (∀ i,7 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,9 ≤ i → final.registers i=s.registers i) ∧
      ticks ≤ 12*s.indices 96000+6 := by
  obtain ⟨ticks,result,he,hh,hw,hm,hdim,hi,hclock⟩:=
    copyWordsProgram_correct (2*s.indices 96000) (s.indices 96001) (s.indices 96002)
      {s with pc:=0} rfl hn hs hd (hsep.elim Or.inr Or.inl)
  have hpc:=copy_halted_pc result hh
  have hr:=NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 9 ticks
    {s with pc:=0} result copy_real_writes he
  have hstart : relocateState setup.length {s with pc:=0}=s := by
    change {s with pc:=8+0}=s
    rw [Nat.add_zero,←hp]
  have hembed:=embedProgram_execute setup copyWordsProgram (restoreCode++sortCode++shiftCode)
    (.indexAdd 0 96900 96990 20) ticks {s with pc:=0} result he
  rw [hstart,←as_copy] at hembed
  refine ⟨ticks,relocateState 8 result,hembed,?_,?_,hm,hi,hr,by omega⟩
  · change 8+result.pc=19
    omega
  · intro j hj
    apply Complex.ext
    · exact hw (2*j) (by omega)
    · exact hw (2*j+1) (by omega)

theorem restored_indices (initial copied : MachineState)
    (h : ∀ i,7 ≤ i → copied.indices i=(setupState initial).indices i) :
    (restored copied).indices 0=initial.indices 0 ∧
      (∀ i,7 ≤ i → i < 96900 → (restored copied).indices i=initial.indices i) := by
  have hz : copied.indices 96990=0 := by simpa [setupState] using h 96990 (by omega)
  have h0 : copied.indices 96900=initial.indices 0 := by simpa [setupState] using h 96900 (by omega)
  have h15 : copied.indices 96901=initial.indices 15 := by simpa [setupState] using h 96901 (by omega)
  have h16 : copied.indices 96902=initial.indices 16 := by simpa [setupState] using h 96902 (by omega)
  constructor
  · simp [restored,hz,h0]
  · intro i hi hb
    by_cases he15 : i=15
    · subst i
      simp [restored,hz,h15]
    · by_cases he16 : i=16
      · subst i
        simp [restored,hz,h16]
      · have hc:=h i hi
        simp [restored,Function.update_of_ne he15,Function.update_of_ne he16,
          Function.update_of_ne (by omega : i≠0),hc,setupState,
          Function.update_of_ne (by omega : i≠96900),Function.update_of_ne (by omega : i≠96901),
          Function.update_of_ne (by omega : i≠96902),Function.update_of_ne (by omega : i≠96990),
          Function.update_of_ne (by omega : i≠96991)]

end NLAComplexSortShiftCopy
end
