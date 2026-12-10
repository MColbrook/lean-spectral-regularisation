module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSDataWork

@[expose] public section

/-! Actual counted-loop increment and harmless PC/memory transports for
its invariant. The increment uses the stored outer one word119094=1. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorGSState
open DeterministicSpectralRegularisation
open NLALocalIterationLowNumeratorGSData NLALocalIterationLowNumeratorCore
open NLALocalIterationLowNumeratorInitializationData

theorem saved_ne_counter (i : ℕ) (h : SavedIndex i) : i≠119016 := by
  unfold SavedIndex at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

theorem layout_ne_counter (i : ℕ) (h : LayoutIndex i) : i≠119016 := by
  unfold LayoutIndex at h
  omega

theorem core_bump {original s : MachineState} {j q : ℕ} (h : Core original j q s) (pc : ℕ) :
    Core original (j+1) q (countedLoopBump s 119016 119094 pc) := by
  have hi (i : ℕ) (hh : i≠119016) : (countedLoopBump s 119016 119094 pc).indices i=s.indices i := by
    simp [countedLoopBump,hh]
  refine ⟨NLALocalIterationLowNumeratorSave.Saved.transfer h.toSaved (fun i hh=>hi i (saved_ne_counter i hh)),
    NLALocalIterationLowNumeratorLayoutMetadata.Layout.transfer h.toLayout (fun i hh=>hi i (layout_ne_counter i hh)),⟨?_,?_⟩⟩
  · simp [countedLoopBump,h.column,h.one]
  · exact (hi _ (by decide)).trans h.active

theorem invariant_pc {original s : MachineState} {e : ℕ} (h : Invariant original e s) (pc : ℕ) :
    Invariant original e {s with pc:=pc} :=
  ⟨h.core.output_pc pc,h.processed_le,h.orthogonal,h.column_span,h.flags_actual,h.flags_window,
    h.future_basis,h.future_coefficients,h.past_future_coefficients,h.reconstruction,h.memory,h.indices,h.registers⟩

theorem arrays_of_memory (original left right : MachineState) (hm : left.memory=right.memory) :
    NLALocalIterationLowNumeratorGSData.basis original left=NLALocalIterationLowNumeratorGSData.basis original right ∧
    NLALocalIterationLowNumeratorGSData.coefficients original left=NLALocalIterationLowNumeratorGSData.coefficients original right ∧
    NLALocalIterationLowNumeratorGSData.flags original left=NLALocalIterationLowNumeratorGSData.flags original right := by
  refine ⟨?_,?_,?_⟩
  · funext i k
    change star (NLAPolynomialDegree.readComplex left.memory _ _)=star (NLAPolynomialDegree.readComplex right.memory _ _)
    rw [hm]
  · funext k j
    change star (NLAPolynomialDegree.readComplex left.memory _ _)=star (NLAPolynomialDegree.readComplex right.memory _ _)
    rw [hm]
  · funext k
    change left.memory _=right.memory _
    rw [hm]

end NLALocalIterationLowNumeratorGSState
end
