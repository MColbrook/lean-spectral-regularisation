module

public import SpectralRegularisation.Implementation.AdjugateMinorControlWork

@[expose] public section

noncomputable section
namespace NLAAdjugateMinorStage
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAAdjugateMinorProgram NLAAdjugateMinorCache NLAAdjugateMinorControl

def assignmentResult (b next : ℕ) (xs : List Assignment) (s : MachineState) : MachineState :=
 callResult b next (run xs {s with pc:=0})

theorem assignments_execute (b next : ℕ) (xs : List Assignment) (hb : b<12)
 (hBlock : block b=call b next (program xs)) (s : MachineState) (hp : s.pc=address b) :
 execute batchProgram (xs.length+1) s=some (assignmentResult b next xs s) := by
 obtain ⟨he,hh,_⟩:=program_correct xs {s with pc:=0} rfl
 exact execute_call b next (program xs) hb hBlock s _ hp xs.length he hh

theorem assignment_memory (b next : ℕ) (xs : List Assignment) (s : MachineState) :
 (assignmentResult b next xs s).memory=s.memory := run_memory xs {s with pc:=0}

theorem assignment_reals (b next : ℕ) (xs : List Assignment) (s : MachineState) :
 (assignmentResult b next xs s).registers=s.registers := run_reals xs {s with pc:=0}

theorem assignment_high (b next : ℕ) (xs : List Assignment)
 (hx : xs=setupAssignments ∨ xs=prefixAssignments ∨ xs=suffixAssignments ∨ xs=returnAssignments)
 (s : MachineState) (i : ℕ) (hi : 52100 ≤ i) :
 (assignmentResult b next xs s).indices i=s.indices i := assignments_high xs hx {s with pc:=0} i hi

theorem cached_pc (k source output deletedRow deletedCol row pc : ℕ) (s : MachineState)
 (h : Cached k source output deletedRow deletedCol row s) :
 Cached k source output deletedRow deletedCol row {s with pc:=pc} :=
 cached_transfer k source output deletedRow deletedCol row s _ h (fun _ _=>rfl)

theorem prefix_result_cached (k source output deletedRow deletedCol row : ℕ) (s : MachineState)
 (h : Cached k source output deletedRow deletedCol row s) :
 Cached k source output deletedRow deletedCol row (assignmentResult 5 6 prefixAssignments s) := by
 exact cached_transfer k source output deletedRow deletedCol row _ _
  (prefix_cached k source output deletedRow deletedCol row {s with pc:=0}
   (cached_pc k source output deletedRow deletedCol row 0 s h)) (fun _ _=>rfl)

theorem suffix_result_cached (k source output deletedRow deletedCol row : ℕ) (s : MachineState)
 (h : Cached k source output deletedRow deletedCol row s) :
 Cached k source output deletedRow deletedCol row (assignmentResult 7 8 suffixAssignments s) := by
 exact cached_transfer k source output deletedRow deletedCol row _ _
  (suffix_cached k source output deletedRow deletedCol row {s with pc:=0}
   (cached_pc k source output deletedRow deletedCol row 0 s h)) (fun _ _=>rfl)

end NLAAdjugateMinorStage
end
