module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPrologProgramWork

@[expose] public section

/-! Internal, actually constructed metadata for the thin numerator loop.
The full raw endpoint must produce this core using its saved initializer.
The temporary116xxx fields remain excluded until actual final restoration. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCore
open DeterministicSpectralRegularisation
open NLALocalIterationLowNumeratorInitializationData

def Protected (i : ℕ) : Prop := SavedIndex i ∨ LayoutIndex i ∨ i=119016 ∨ i=119018

def Outside (i : ℕ) : Prop := 59700 <= i ∧ (i < 119000 ∨ 119200 <= i) ∧
  (i < 116060 ∨ 116093 <= i)

structure Core (original : MachineState) (j q : ℕ) (s : MachineState) : Prop extends
    Saved original s,Layout (original.indices 0) (original.indices 1) (original.indices 31) s,Counters j q s

theorem Core.transfer {original before after : MachineState} {j q : ℕ} (h : Core original j q before)
    (hi : ∀ i,Protected i → after.indices i=before.indices i) : Core original j q after :=
  ⟨NLALocalIterationLowNumeratorSave.Saved.transfer h.toSaved (fun i hh=>hi i (Or.inl hh)),
    NLALocalIterationLowNumeratorLayoutMetadata.Layout.transfer h.toLayout (fun i hh=>hi i (Or.inr (Or.inl hh))),
    NLALocalIterationLowNumeratorSave.Counters.transfer h.toCounters (fun i hh=>hi i (by rcases hh with hh|hh;exact Or.inr (Or.inr (Or.inl hh));exact Or.inr (Or.inr (Or.inr hh))))⟩

theorem Core.output_pc {original final : MachineState} {j q : ℕ} (h : Core original j q final) (pc : ℕ) :
    Core original j q {final with pc:=pc} :=
  ⟨NLALocalIterationLowNumeratorInitializationExecution.saved_output_pc h.toSaved pc,
    NLALocalIterationLowNumeratorInitializationExecution.layout_output_pc h.toLayout pc,
    NLALocalIterationLowNumeratorInitializationExecution.counters_output_pc h.toCounters pc⟩

theorem initialized_core {initial final : MachineState} (h : Initialized initial final) : Core initial 0 0 final :=
  ⟨h.saved,h.layout,h.counters⟩

theorem protected_high (i : ℕ) (h : Protected i) : 119000 <= i := by
  unfold Protected SavedIndex LayoutIndex at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

theorem protected_helper_banks (i : ℕ) (h : Protected i) : i < 119050 ∨ 119093 <= i := by
  unfold Protected SavedIndex LayoutIndex at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

end NLALocalIterationLowNumeratorCore
end
