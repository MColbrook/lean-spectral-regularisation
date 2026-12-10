module

public import SpectralRegularisation.Implementation.RootIndividualRoundLoopFiniteWork
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualLoop
open DeterministicSpectralRegularisation

/-- Price the actual calls in the compiled loop by its returned update
counter. The termination fuel is not charged as an executed iteration. -/
theorem finite_execution_priced (body : Program) (N : ℕ) (U : ℝ)
    (Inv Out : ℕ→MachineState→Prop)
    (cap : ∀ j s,Inv j s → j<N)
    (at_zero : ∀ j s,Inv j s → s.indices 114016≠1 → Out j (exitState body s))
    (update : ∀ j s,Inv j s → s.indices 114016=1 →
      ∃ (t : ℕ) (f : MachineState),execute body t (ready s)=some f ∧ Halted body f ∧
        Inv (j+1) (ready f) ∧ (t:ℝ)≤U)
    (remaining j : ℕ) (s : MachineState) (total : j+remaining=N) (pc : s.pc=0) (inv : Inv j s) :
    ∃ (t : ℕ) (f : MachineState) (k : ℕ),execute (program body) t s=some f ∧
      Halted (program body) f ∧ Out k f ∧ j≤k ∧ (t:ℝ)≤((k-j:ℕ):ℝ)*(U+4)+3 := by
  induction remaining generalizing j s with
  | zero => have:=cap j s inv;omega
  | succ rem ih =>
    by_cases zero : s.indices 114016≠1
    · refine ⟨3,exitState body s,j,stop_guard body s pc zero,exit_halts body s,at_zero j s inv zero,le_rfl,?_⟩
      simp only [Nat.sub_self,Nat.cast_zero,zero_mul,zero_add]
      norm_num
    · obtain ⟨t,f,ex,hf,next,ct⟩:=update j s inv (not_not.mp zero)
      obtain ⟨u,last,k,eu,hu,done,lower,cu⟩:=ih (j+1) (ready f) (by omega) rfl next
      have one:=positive_round body s f pc (not_not.mp zero) ex hf
      refine ⟨((3+t)+1)+u,last,k,?_,hu,done,by omega,?_⟩
      · rw [execute_add,one,Option.bind_some,eu]
      · have diff : k-j=k-(j+1)+1:=by omega
        rw [diff]
        push_cast
        nlinarith only [ct,cu]

end NLARootIndividualLoop
end
