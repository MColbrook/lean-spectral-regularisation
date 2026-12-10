module

public import SpectralRegularisation.Implementation.ComplexDiskFilterNormalizedWork

@[expose] public section

/-! Proof-only physical readback link for repeated stable filtering. No
instruction, extra trace or changed cost is introduced. Equal complex values
may carry different logical labels; no injectivity is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexDiskFilterReadback
open DeterministicSpectralRegularisation NLAComplexDiskFilterExecution
  NLAComplexDiskFilterMemory NLAComplexDiskFilterNormalized

theorem input_model_of_words (s : MachineState) (xs : List ℂ)
    (hCount : s.indices 0=xs.length) (hWords : Words s.memory (s.indices 15) xs) :
    (List.range (s.indices 0)).map (inputValue s)=xs := by
  apply List.ext_getElem
  · simp [hCount]
  · intro i hi hix
    have hw:=hWords i xs[i] (by simp [hix])
    simp only [List.getElem_map,List.getElem_range]
    exact Complex.ext hw.1 hw.2

theorem normalizedProgram_next_model_in_caller {α : Type*}
    (before after : Program) (stop : Instruction) (s : MachineState)
    (hpc : s.pc=before.length) (values : α→ℂ) (L : List α)
    (hInput : (List.range (s.indices 0)).map (inputValue s)=L.map values)
    (hSep : Disjoint (Set.Ico (s.indices 15) (s.indices 15+2*s.indices 0))
      (Set.Ico (s.indices 16) (s.indices 16+2*s.indices 0))) :
    let labels:=NLAMedianDiskFilter.filterDisk values ⟨s.registers 8,s.registers 9⟩ (s.registers 10) L
    ∃ q u,execute (embedProgram before normalizedProgram after stop) q s=some u ∧
      (embedProgram before normalizedProgram after stop)[u.pc]?=some stop ∧
      q≤17*s.indices 0+13 ∧ u.indices 0=labels.length ∧ u.indices 1=labels.length ∧
      u.indices 15=s.indices 16 ∧ u.indices 16=s.indices 15 ∧
      Words u.memory (u.indices 15) (labels.map values) ∧
      (List.range (u.indices 0)).map (inputValue u)=labels.map values ∧
      Disjoint (Set.Ico (u.indices 15) (u.indices 15+2*u.indices 0))
        (Set.Ico (u.indices 16) (u.indices 16+2*u.indices 0)) ∧
      (∀ a,a∉Set.Ico (s.indices 16) (s.indices 16+2*labels.length) → u.memory a=s.memory a) ∧
      (∀ a∈Set.Ico (s.indices 15) (s.indices 15+2*s.indices 0),u.memory a=s.memory a) ∧
      (∀ r,20≤r → u.indices r=s.indices r) ∧ (∀ r,8≤r → u.registers r=s.registers r) := by
  obtain ⟨q,u,he,hs,hq,h0,h1,h15,h16,hw,hSepF,ho,hi,hn,hr⟩:=
    normalizedProgram_labelled_in_caller before after stop s hpc values L hInput hSep
  refine ⟨q,u,he,hs,hq,h0,h1,h15,h16,hw,?_,hSepF,ho,hi,hn,hr⟩
  apply input_model_of_words u _ _ hw
  simpa only [List.length_map] using h0

end NLAComplexDiskFilterReadback
end
