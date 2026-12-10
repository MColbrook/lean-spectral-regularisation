module

public import SpectralRegularisation.Implementation.AdjugateVectorCacheWork

@[expose] public section

noncomputable section
namespace NLAAdjugateVectorStage
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAAdjugateVectorProgram NLAAdjugateVectorCache

def assignmentResult (b next : ℕ) (xs : List Assignment) (s : MachineState) : MachineState :=
 callResult b next (run xs {s with pc:=0})

theorem assignments_execute (b next : ℕ) (xs : List Assignment) (hb : b<11)
 (hBlock : block b=call b next (program xs)) (s : MachineState) (hp : s.pc=address b) :
 execute vectorProgram (xs.length+1) s=some (assignmentResult b next xs s) := by
 obtain ⟨he,hh,_⟩:=program_correct xs {s with pc:=0} rfl
 exact execute_call b next (program xs) hb hBlock s _ hp xs.length he hh

theorem assignment_memory (b next : ℕ) (xs : List Assignment) (s : MachineState) :
 (assignmentResult b next xs s).memory=s.memory := run_memory xs {s with pc:=0}

theorem assignment_reals (b next : ℕ) (xs : List Assignment) (s : MachineState) :
 (assignmentResult b next xs s).registers=s.registers := run_reals xs {s with pc:=0}

theorem assignment_high (b next : ℕ) (xs : List Assignment)
 (hx : xs∈[cacheAssignments,columnAssignments,rowAssignments,returnAssignments])
 (s : MachineState) (i : ℕ) (hi : 55100 ≤ i) :
 (assignmentResult b next xs s).indices i=s.indices i := assignments_high xs hx {s with pc:=0} i hi

theorem cached_pc (k output row col flag pc : ℕ) (s : MachineState)
 (h : Cached k output row col flag s) : Cached k output row col flag {s with pc:=pc} :=
 cached_transfer k output row col flag s _ h (fun _ _=>rfl)

theorem assignment_cached (b next k output row col flag : ℕ) (xs : List Assignment)
 (hx : xs∈[columnAssignments,rowAssignments,returnAssignments])
 (s : MachineState) (h : Cached k output row col flag s) :
 Cached k output row col flag (assignmentResult b next xs s) :=
 cached_transfer k output row col flag _ _
  (arguments_cached k output row col flag xs hx {s with pc:=0} (cached_pc k output row col flag 0 s h))
  (fun _ _=>rfl)

end NLAAdjugateVectorStage
end
