module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.LargeAnnulusIterationWork

@[expose] public section

/-! Fixed charged metadata and continuation code for the finite chain.
The remaining count is an ordinary Nat register, computed separately by the
charged depth routine. All polynomial/query parameters are copied from the
ordinary input, and survive every iteration in registers above4805.
An exhausted chain retains its actual last disk in reals10,11,12. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusChainPreparation
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 30024 0,.literal 30025 1,
  .add 30000 0 30024,.add 30001 15 30024,
  .add 30002 17 30024,.add 30003 197 30024]

def setupProgram : Program:=program setupAssignments

def continuationProgram : Program:=[
  .indexSub 30030 30030 30025 1,
  .indexBranchLT 30024 30030 2 8,
  .copy 0 10 3,.copy 1 11 4,
  .indexAdd 0 30000 30024 5,
  .indexAdd 15 30001 30024 6,
  .indexAdd 17 30002 30024 7,
  .indexAdd 197 30003 30024 8,.halt]

def finished (s : MachineState) : MachineState:=
  {s with pc:=8,indices:=Function.update s.indices 30030 (s.indices 30030-s.indices 30025)}

def repeated (s : MachineState) : MachineState:=
  let f:=Function.update (Function.update s.registers 0 (s.registers 10)) 1 (s.registers 11)
  let g:=Function.update s.indices 30030 (s.indices 30030-s.indices 30025)
  let g:=Function.update g 0 (s.indices 30000+s.indices 30024)
  let g:=Function.update g 15 (s.indices 30001+s.indices 30024)
  let g:=Function.update g 17 (s.indices 30002+s.indices 30024)
  let g:=Function.update g 197 (s.indices 30003+s.indices 30024)
  {s with pc:=8,registers:=f,indices:=g}

theorem setupProgram_length : setupProgram.length=7 := by
  simp [setupProgram,program_length,setupAssignments]

theorem continuationProgram_length : continuationProgram.length=9 := rfl

theorem setup_index_frame (s : MachineState) (i : ℕ)
    (hi : i∉[30000,30001,30002,30003,30024,30025]) :
    (run setupAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp [setupAssignments] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [destination]

theorem setupProgram_correct (s : MachineState) (hpc : s.pc=0) :
    execute setupProgram 6 s=some (run setupAssignments s) ∧
      Halted setupProgram (run setupAssignments s) ∧
      (run setupAssignments s).pc=6 ∧
      (run setupAssignments s).indices 30024=0 ∧
      (run setupAssignments s).indices 30025=1 ∧
      (run setupAssignments s).indices 30000=s.indices 0 ∧
      (run setupAssignments s).indices 30001=s.indices 15 ∧
      (run setupAssignments s).indices 30002=s.indices 17 ∧
      (run setupAssignments s).indices 30003=s.indices 197 ∧
      (run setupAssignments s).memory=s.memory ∧
      (run setupAssignments s).registers=s.registers := by
  obtain ⟨he,hh,hp⟩:=program_correct setupAssignments s hpc
  refine ⟨he,hh,hp,?_,?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _⟩ <;>
    simp [setupAssignments,run,applyAssignment,value,destination]

theorem continuation_halted (s : MachineState) (hpc : s.pc=8) :
    Halted continuationProgram s := by
  simp [Halted,hpc,continuationProgram]

theorem continuation_finished (s : MachineState) (hpc : s.pc=0)
    (hZero : s.indices 30024=0) (hOne : s.indices 30025=1)
    (hLast : s.indices 30030=1) :
    execute continuationProgram 2 s=some (finished s) ∧
      Halted continuationProgram (finished s) ∧
      (finished s).indices 30030=0 ∧ (finished s).registers=s.registers ∧
      (finished s).memory=s.memory := by
  refine ⟨?_,continuation_halted _ rfl,?_,rfl,rfl⟩
  · simp [execute,step,continuationProgram,hpc,finished,hZero,hOne,hLast]
  · simp [finished,hLast,hOne]

theorem continuation_repeated (s : MachineState) (hpc : s.pc=0)
    (hZero : s.indices 30024=0) (hOne : s.indices 30025=1)
    (hMore : 1<s.indices 30030) :
    execute continuationProgram 8 s=some (repeated s) ∧
      Halted continuationProgram (repeated s) := by
  have hPositive : 0<s.indices 30030-1:=by omega
  refine ⟨?_,continuation_halted _ rfl⟩
  simp [execute,step,continuationProgram,hpc,repeated,hZero,hOne,hPositive]

theorem repeated_values (s : MachineState) (hZero : s.indices 30024=0)
    (hOne : s.indices 30025=1) :
    (repeated s).indices 30030=s.indices 30030-1 ∧
      (repeated s).indices 0=s.indices 30000 ∧
      (repeated s).indices 15=s.indices 30001 ∧
      (repeated s).indices 17=s.indices 30002 ∧
      (repeated s).indices 197=s.indices 30003 ∧
      (⟨(repeated s).registers 0,(repeated s).registers 1⟩ : ℂ)=
        NLAThreeShellCentreMachine.outputCentre s ∧
      (repeated s).memory=s.memory := by
  simp [repeated,hZero,hOne,NLAThreeShellCentreMachine.outputCentre]

theorem repeated_index_frame (s : MachineState) (i : ℕ)
    (hi : i∉[0,15,17,197,30030]) : (repeated s).indices i=s.indices i := by
  simp only [List.mem_cons,List.mem_singleton,not_or] at hi
  simp [repeated,Function.update_of_ne,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2]

theorem repeated_real_frame (s : MachineState) (i : ℕ) (h0 : i≠0) (h1 : i≠1) :
    (repeated s).registers i=s.registers i := by
  simp [repeated,Function.update_of_ne,h0,h1]

theorem finished_index_frame (s : MachineState) (i : ℕ) (hi : i≠30030) :
    (finished s).indices i=s.indices i := by
  simp [finished,Function.update_of_ne,hi]

end NLALargeAnnulusChainPreparation
end
