module

public import SpectralRegularisation.Implementation.RootFirstIndividualCallDataWork
public import SpectralRegularisation.Implementation.RootFirstIndividualCallWeightsWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Three actual source-pointer setters. Every span, inverse identity and
nonnegative single-word gamma input is derived from first-selection output.
The setup preserves source memory and all REAL words. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualCall
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA

theorem setup_safe : Safe setupAssignments := by decide

theorem direction_input_values (s : MachineState) :
    (directionInput s).indices 0=s.indices 0 ∧ (directionInput s).indices 31=s.indices 31 ∧
      (directionInput s).indices 110001=s.indices 120002 ∧
      (directionInput s).indices 110002=s.indices 120003 ∧
      (directionInput s).indices 110003=s.indices 114012 := by
  simp [directionInput,headerData,setupAssignments,run,applyAssignment,destination,value]

theorem direction_input_data (s : MachineState) :
    (directionInput s).memory=s.memory ∧ (directionInput s).registers=s.registers :=
  ⟨run_memory _ _,run_reals _ _⟩

theorem direction_input_index_frame (s : MachineState) (i : ℕ)
    (hi : i∉[110001,110002,110003,121090,121091,121092]) :
    (directionInput s).indices i=s.indices i := by
  have hRun : (directionInput s).indices i=(headerData s).indices i := by
    change (run setupAssignments {headerData s with pc:=0}).indices i=(headerData s).indices i
    apply run_index_outside
    intro a ha
    simp only [setupAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> simp only [destination] <;>
      intro he <;> apply hi <;> simp [he]
  rw [hRun]
  have h0 : i≠121090 := fun he=>hi (by simp [he])
  have h1 : i≠121091 := fun he=>hi (by simp [he])
  have h2 : i≠121092 := fun he=>hi (by simp [he])
  simp only [headerData,Function.update_of_ne h0,Function.update_of_ne h1,Function.update_of_ne h2]

theorem setup_executes (s : MachineState) :
    execute (NLANaturalIndexCode.program setupAssignments) 3 {headerData s with pc:=0}=
      some (run setupAssignments {headerData s with pc:=0}) ∧
      Halted (NLANaturalIndexCode.program setupAssignments) (run setupAssignments {headerData s with pc:=0}) := by
  have h:=NLANaturalIndexCode.program_correct setupAssignments {headerData s with pc:=0} rfl
  exact ⟨by simpa only [show setupAssignments.length=3 by decide] using h.1,h.2.1⟩

theorem direction_inputs_from_selection (n : ℕ) (A : CMatrix n) (delta : ℝ) (seedProgram : Program)
    (p : NLARootLocalStagePotential.Parameters) (initial : MachineState)
    (h : NLARootLiteralFirstSelection.Result n A delta seedProgram p initial) :
    Inputs n initial (directionInput initial) := by
  have hv:=direction_input_values initial
  have hm:=direction_input_data initial
  have hw:=selection_weight_inputs n A delta seedProgram p initial h
  refine ⟨rfl,hv.1.trans h.reference.dimension,hm.1,hm.2,
    hv.2.2.1,hv.2.2.2.1,hv.2.2.2.2,hv.2.1,?_,?_,?_,?_,?_,?_⟩
  · rw [hv.2.2.1,hv.2.1]
    exact h.reference.x_span
  · rw [hv.2.2.2.1,hv.2.1]
    exact h.reference.w_span
  · rw [hv.2.2.2.2,hv.2.1]
    exact hw.1
  · rw [hm.1,hv.2.2.1,hv.2.2.2.1]
    exact h.reference.inverse
  · intro i
    rw [hm.1,hv.2.2.2.2]
    exact (h.selector_words i).2.2
  · intro i
    rw [hm.1,hv.2.2.2.2]
    exact hw.2 i

end NLARootFirstIndividualCall
end

