module

public import SpectralRegularisation.Implementation.ComplexDiskFilterExecutionWork
public import SpectralRegularisation.Implementation.MedianDiskFilterWork

@[expose] public section

/-! AI semantics-only links. Labels and complex norms are proof specifications;
the fixed25-entry RAM code uses only ordinary words and field comparisons. -/
noncomputable section
namespace NLAComplexDiskFilterLink
open DeterministicSpectralRegularisation NLAComplexDiskFilterProgram
open NLAComplexDiskFilterMemory NLAComplexDiskFilterAlgebra NLAComplexDiskFilterExecution
open NLAMedianDiskFilter

theorem filter_map_values {α : Type*} (values : α → ℂ) (L : List α) (Y : ℂ) (t : ℝ) :
    filterDisk id Y t (L.map values)=(filterDisk values Y t L).map values := by
  induction L with
  | nil => simp [filterDisk]
  | cons a L ih =>
    simp only [filterDisk,id_eq] at ih
    by_cases h : Complex.normSq (values a-Y)≤t*t
    all_goals simp [filterDisk,h,ih]

theorem outputValues_eq_filterDisk (s : MachineState) :
    outputValues s=filterDisk id (⟨s.registers 8,s.registers 9⟩:ℂ) (s.registers 10)
      ((List.range (s.indices 0)).map (inputValue s)) := rfl

theorem outputValues_eq_labels (s : MachineState) :
    outputValues s=(filterDisk (inputValue s) (⟨s.registers 8,s.registers 9⟩:ℂ)
      (s.registers 10) (List.range (s.indices 0))).map (inputValue s) := by
  exact (retained_eq_filter (inputValue s) _ _ _).symm.trans
    (retained_eq_labels (inputValue s) _ _ _)

theorem outputValues_length_le (s : MachineState) : (outputValues s).length≤s.indices 0 := by
  simpa only [retained_eq_filter,outputValues] using
    retained_length_le (inputValue s) (⟨s.registers 8,s.registers 9⟩:ℂ) (s.registers 10) (s.indices 0)

theorem filterDisk_eq_closedDisk (L : List ℂ) (Y : ℂ) (t : ℝ) (ht : 0≤t) :
    filterDisk id Y t L=L.filter (fun z=>decide (‖z-Y‖≤t)) := by
  induction L with
  | nil => simp [filterDisk]
  | cons z L ih =>
    simp only [filterDisk,id_eq] at ih
    by_cases hs : Complex.normSq (z-Y)≤t*t
    · have hn := (normSq_le_iff (z-Y) t ht).mp hs
      simp [filterDisk,hs,hn,ih]
    · have hn : ¬‖z-Y‖≤t := fun h=>hs ((normSq_le_iff (z-Y) t ht).mpr h)
      simp [filterDisk,hs,hn,ih]

theorem outputValues_eq_model {α : Type*} (s : MachineState) (values : α → ℂ) (L : List α)
    (hInput : (List.range (s.indices 0)).map (inputValue s)=L.map values) :
    outputValues s=(filterDisk values (⟨s.registers 8,s.registers 9⟩:ℂ) (s.registers 10) L).map values := by
  rw [outputValues_eq_filterDisk,hInput]
  exact filter_map_values values L _ _

theorem filterProgram_disk_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc=before.length) (ht : 0≤s.registers 10)
    (hSep : Disjoint (Set.Ico (s.indices 15) (s.indices 15+2*s.indices 0))
      (Set.Ico (s.indices 16) (s.indices 16+2*s.indices 0))) :
    let kept:=((List.range (s.indices 0)).map (inputValue s)).filter
      (fun z=>decide (‖z-(⟨s.registers 8,s.registers 9⟩:ℂ)‖≤s.registers 10))
    ∃ q : ℕ, ∃ u : MachineState, execute (embedProgram before filterProgram after stop) q s=some u ∧
      (embedProgram before filterProgram after stop)[u.pc]?=some stop ∧ q≤17*s.indices 0+8 ∧
      u.indices 1=kept.length ∧ Words u.memory (s.indices 16) kept ∧
      (∀ a, a∉Set.Ico (s.indices 16) (s.indices 16+2*kept.length) → u.memory a=s.memory a) ∧
      (∀ a∈Set.Ico (s.indices 15) (s.indices 15+2*s.indices 0), u.memory a=s.memory a) ∧
      u.indices 0=s.indices 0 ∧ (∀ r, 8≤r → u.indices r=s.indices r) ∧
      (∀ r, 8≤r → u.registers r=s.registers r) := by
  obtain ⟨q,u,hRun,hStop,hCost,hCount,hWords,hOutside,hInput,hN,hNat,hReal⟩ :=
    filterProgram_in_caller before after stop s hpc hSep
  have he : outputValues s=((List.range (s.indices 0)).map (inputValue s)).filter
      (fun z=>decide (‖z-(⟨s.registers 8,s.registers 9⟩:ℂ)‖≤s.registers 10)) := by
    rw [outputValues_eq_filterDisk,filterDisk_eq_closedDisk _ _ _ ht]
  rw [he] at hCount hWords hOutside
  exact ⟨q,u,hRun,hStop,hCost,hCount,hWords,hOutside,hInput,hN,hNat,hReal⟩

theorem filterProgram_labelled_in_caller {α : Type*} (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc=before.length) (values : α → ℂ) (L : List α)
    (hInput : (List.range (s.indices 0)).map (inputValue s)=L.map values)
    (hSep : Disjoint (Set.Ico (s.indices 15) (s.indices 15+2*s.indices 0))
      (Set.Ico (s.indices 16) (s.indices 16+2*s.indices 0))) :
    let labels:=filterDisk values (⟨s.registers 8,s.registers 9⟩:ℂ) (s.registers 10) L
    ∃ q : ℕ, ∃ u : MachineState, execute (embedProgram before filterProgram after stop) q s=some u ∧
      (embedProgram before filterProgram after stop)[u.pc]?=some stop ∧ q≤17*s.indices 0+8 ∧
      u.indices 1=labels.length ∧ Words u.memory (s.indices 16) (labels.map values) ∧
      (∀ a, a∉Set.Ico (s.indices 16) (s.indices 16+2*labels.length) → u.memory a=s.memory a) ∧
      (∀ a∈Set.Ico (s.indices 15) (s.indices 15+2*s.indices 0), u.memory a=s.memory a) ∧
      u.indices 0=s.indices 0 ∧ (∀ r, 8≤r → u.indices r=s.indices r) ∧
      (∀ r, 8≤r → u.registers r=s.registers r) := by
  obtain ⟨q,u,hRun,hStop,hCost,hCount,hWords,hOutside,hOriginal,hN,hNat,hReal⟩ :=
    filterProgram_in_caller before after stop s hpc hSep
  rw [outputValues_eq_model s values L hInput] at hCount hWords hOutside
  simp only [List.length_map] at hCount hOutside
  exact ⟨q,u,hRun,hStop,hCost,hCount,hWords,hOutside,hOriginal,hN,hNat,hReal⟩

end NLAComplexDiskFilterLink
end
