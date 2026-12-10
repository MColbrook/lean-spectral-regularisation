module

public import SpectralRegularisation.Implementation.AdjugateCacheWork

@[expose] public section

noncomputable section
namespace NLAAdjugateStage
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAAdjugateProgram NLAAdjugateCache

def assignmentResult (b next : ℕ) (xs : List Assignment) (s : MachineState) : MachineState :=
 callResult b next (run xs {s with pc:=0})

theorem assignments_execute (b next : ℕ) (xs : List Assignment) (hb : b<20)
 (hBlock : block b=call b next (program xs)) (s : MachineState) (hp : s.pc=address b) :
 execute adjugateProgram (xs.length+1) s=some (assignmentResult b next xs s) := by
 obtain ⟨he,hh,_⟩:=program_correct xs {s with pc:=0} rfl
 exact execute_call b next (program xs) hb hBlock s _ hp xs.length he hh

theorem assignment_memory (b next : ℕ) (xs : List Assignment) (s : MachineState) :
 (assignmentResult b next xs s).memory=s.memory := run_memory xs {s with pc:=0}

theorem assignment_reals (b next : ℕ) (xs : List Assignment) (s : MachineState) :
 (assignmentResult b next xs s).registers=s.registers := run_reals xs {s with pc:=0}

theorem assignment_high (b next : ℕ) (xs : List Assignment)
 (hx : xs∈[setupAssignments,minorAssignments,determinantAssignments,maximumAssignments,
  divisionAssignments,emptyAssignments,selectedAssignments,returnAssignments])
 (s : MachineState) (i : ℕ) (hi : 54100 ≤ i) :
 (assignmentResult b next xs s).indices i=s.indices i := assignments_high xs hx {s with pc:=0} i hi

theorem static_pc (k source output pc : ℕ) (s : MachineState)
 (h : StaticCache k source output s) : StaticCache k source output {s with pc:=pc} :=
 static_transfer k source output s _ h (fun _ _=>rfl)

theorem arguments_static (k source output : ℕ) (xs : List Assignment)
 (hx : xs∈[minorAssignments,determinantAssignments,maximumAssignments,divisionAssignments])
 (s : MachineState) (h : StaticCache k source output s) : StaticCache k source output (run xs s) := by
 apply static_transfer k source output s _ h
 intro i hi
 apply run_index_outside
 intro a ha
 have hd : ∀ a∈xs,destination a<54000 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;>
   simp [minorAssignments,determinantAssignments,maximumAssignments,divisionAssignments,destination]
 have hh:=hd a ha
 omega

theorem arguments_result_static (b next k source output : ℕ) (xs : List Assignment)
 (hx : xs∈[minorAssignments,determinantAssignments,maximumAssignments,divisionAssignments])
 (s : MachineState) (h : StaticCache k source output s) :
 StaticCache k source output (assignmentResult b next xs s) :=
 static_transfer k source output _ _
  (arguments_static k source output xs hx {s with pc:=0} (static_pc k source output 0 s h))
  (fun _ _=>rfl)

end NLAAdjugateStage
end
