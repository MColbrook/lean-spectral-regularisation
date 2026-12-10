module

public import SpectralRegularisation.Implementation.RootIndividualRoundLoopCompilerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualLoop
open DeterministicSpectralRegularisation

theorem finite_execution (body : Program) (N : ℕ) (Inv : ℕ→MachineState→Prop) (Done : MachineState→Prop)
    (cap : ∀ j s,Inv j s → j<N)
    (at_zero : ∀ j s,Inv j s → s.indices 114016≠1 → Done (exitState body s))
    (update : ∀ j s,Inv j s → s.indices 114016=1 →
      ∃ (t : ℕ) (f : MachineState),execute body t (ready s)=some f ∧ Halted body f ∧ Inv (j+1) (ready f))
    (remaining j : ℕ) (s : MachineState) (total : j+remaining=N) (pc : s.pc=0) (inv : Inv j s) :
    ∃ (t : ℕ) (f : MachineState),execute (program body) t s=some f ∧ Halted (program body) f ∧ Done f := by
  induction remaining generalizing j s with
  | zero => have := cap j s inv; omega
  | succ rem ih =>
    by_cases zero : s.indices 114016≠1
    · exact ⟨3,exitState body s,stop_guard body s pc zero,exit_halts body s,at_zero j s inv zero⟩
    · obtain ⟨t,f,ex,hf,next⟩:=update j s inv (not_not.mp zero)
      obtain ⟨u,last,eu,hu,done⟩:=ih (j+1) (ready f) (by omega) rfl next
      have one:=positive_round body s f pc (not_not.mp zero) ex hf
      refine ⟨((3+t)+1)+u,last,?_,hu,done⟩
      rw [execute_add,one,Option.bind_some,eu]
end NLARootIndividualLoop
end
