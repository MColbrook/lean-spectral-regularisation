module

public import SpectralRegularisation.Implementation.AdjugateStageWork

@[expose] public section

noncomputable section
namespace NLAAdjugateArgumentFrames
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAAdjugateProgram NLAAdjugateStage

theorem arguments_indices (xs : List Assignment)
 (hx : xs∈[minorAssignments,determinantAssignments,maximumAssignments,divisionAssignments])
 (s : MachineState) (i : ℕ) (hi : 54000 ≤ i) : (run xs s).indices i=s.indices i := by
 apply run_index_outside
 intro a ha
 have hd : ∀ a∈xs,destination a<54000 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;>
   simp [minorAssignments,determinantAssignments,maximumAssignments,divisionAssignments,destination]
 have hh:=hd a ha
 omega

theorem result_indices (b next : ℕ) (xs : List Assignment)
 (hx : xs∈[minorAssignments,determinantAssignments,maximumAssignments,divisionAssignments])
 (s : MachineState) (i : ℕ) (hi : 54000 ≤ i) :
 (assignmentResult b next xs s).indices i=s.indices i := arguments_indices xs hx {s with pc:=0} i hi

end NLAAdjugateArgumentFrames
end
