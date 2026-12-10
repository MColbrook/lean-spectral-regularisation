module

public import SpectralRegularisation.Implementation.RootIndividualCoordinateCoreWork
public import SpectralRegularisation.Implementation.RootAdoptionRootExecutionWork

@[expose] public section

/-! Restore the original dimension and install the raw coefficient,
ordinary row, right column, and reference eigenbasis for the root code.
The candidate computation can subsequently use the normalized tables. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualCoordinateCall
open DeterministicSpectralRegularisation NLANaturalIndexCode

def rootSet : List Assignment := [
  .literal 128338 0,.add 0 128310 128338,.literal 1 1,.literal 2 1,
  .add 15 120004 128338,.add 16 128313 128338,.add 17 110013 128338,.add 18 110012 128338,
  .add 19 120002 128338,.add 20 120003 128338,.add 21 127205 128338,.add 31 128315 128338]

def rootReady (f : MachineState) := run rootSet f

theorem root_words (s : MachineState) :
    let f:=rootReady s
    f.indices 0=s.indices 128310 ∧ f.indices 1=1 ∧ f.indices 2=1 ∧
      f.indices 15=s.indices 120004 ∧ f.indices 16=s.indices 128313 ∧
      f.indices 17=s.indices 110013 ∧ f.indices 18=s.indices 110012 ∧
      f.indices 19=s.indices 120002 ∧ f.indices 20=s.indices 120003 ∧ f.indices 21=s.indices 127205 ∧
      f.indices 31=s.indices 128315 ∧ f.indices 91010=s.indices 91010 := by
  simp [rootReady,rootSet,run,applyAssignment,destination,value,Function.update]

theorem root_high (s : MachineState) (i : ℕ) (hi : 90000 ≤ i) (ne : i≠128338) :
    (rootReady s).indices i=s.indices i := by
  apply run_index_outside rootSet s i
  intro a ha
  simp only [rootSet,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

end NLARootIndividualCoordinateCall
end
