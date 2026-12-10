module

public import SpectralRegularisation

@[expose] public section

/-! A compiled terminal loop reads the actual violation count in word 114013.
The loop writes zero to scratch index 6, branches to the embedded update when the count is
positive, and returns to the guard after that update halts. Its execution bound includes
both guard instructions and the back edge. The finite bound is a proof parameter and never
a runtime instruction or a supplied stop flag. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalLoop
open DeterministicSpectralRegularisation

def head (body : Program) : Program :=
  [.indexLiteral 6 0 1,.indexBranchLT 6 114013 2 (2+body.length)]

def program (body : Program) : Program :=
  embedProgram (head body) body [.halt] (.indexLiteral 6 0 0)

def ready (s : MachineState) : MachineState :=
  {s with pc:=0,indices:=Function.update s.indices 6 0}

def exitState (body : Program) (s : MachineState) : MachineState :=
  {ready s with pc:=2+body.length}

theorem head_length (body : Program) : (head body).length=2 := rfl

theorem exit_halts (body : Program) (s : MachineState) :
    Halted (program body) (exitState body s) := by
  have g:=instruction_at_prefix ((head body)++body.map (relocateInstruction 2 (.indexLiteral 6 0 0))) [] .halt
  simpa only [Halted,program,embedProgram,exitState,head_length,List.length_append,List.length_map,List.append_assoc,List.append_nil] using g

theorem stop_guard (body : Program) (s : MachineState) (pc : s.pc=0) (zero : s.indices 114013=0) :
    execute (program body) 2 s=some (exitState body s) := by
  have a : (program body)[0]?=some (.indexLiteral 6 0 1):=rfl
  have b : (program body)[1]?=some (.indexBranchLT 6 114013 2 (2+body.length)):=rfl
  simp [execute,step,pc,a,b,ready,exitState,Function.update_apply,zero]

theorem positive_guard (body : Program) (s : MachineState) (pc : s.pc=0) (nonzero : s.indices 114013≠0) :
    execute (program body) 2 s=some (relocateState 2 (ready s)) := by
  have a : (program body)[0]?=some (.indexLiteral 6 0 1):=rfl
  have b : (program body)[1]?=some (.indexBranchLT 6 114013 2 (2+body.length)):=rfl
  have pos : 0<s.indices 114013:=Nat.pos_of_ne_zero nonzero
  simp [execute,step,pc,a,b,ready,relocateState,Function.update_apply,pos]

private theorem run_follow {p : Program} {s f g : MachineState} {t u : ℕ}
    (ht : execute p t s=some f) (hu : execute p u f=some g) : execute p (t+u) s=some g := by
  rw [execute_add, ht, Option.bind_some, hu]

theorem positive_round (body : Program) (s f : MachineState) {t : ℕ} (pc : s.pc=0) (nonzero : s.indices 114013≠0)
    (run : execute body t (ready s)=some f) (halt : Halted body f) :
    execute (program body) ((2+t)+1) s=some (ready f) := by
  have first:=positive_guard body s pc nonzero
  have inside:=embedProgram_execute (head body) body [.halt] (.indexLiteral 6 0 0) t (ready s) f run
  have fetch:=embedProgram_halt_target (head body) body [.halt] (.indexLiteral 6 0 0) f halt
  rw [head_length] at inside fetch
  change execute (program body) t (relocateState 2 (ready s))=some (relocateState 2 f) at inside
  change (program body)[2+f.pc]?=some (.indexLiteral 6 0 0) at fetch
  have back : execute (program body) 1 (relocateState 2 f)=some (ready f):=by simp [execute,step,fetch,ready,relocateState]
  exact run_follow (run_follow first inside) back

theorem bounded_execution (body : Program) (N K : ℕ) (Inv : ℕ→MachineState→Prop) (Done : MachineState→Prop)
    (cap : ∀ j s,Inv j s → j<N)
    (done_at_zero : ∀ j s,Inv j s → s.indices 114013=0 → Done (exitState body s))
    (update : ∀ j s,Inv j s → s.indices 114013≠0 →
      ∃ (t : ℕ) (f : MachineState),execute body t (ready s)=some f ∧ Halted body f ∧ t≤K ∧ Inv (j+1) (ready f))
    (remaining j : ℕ) (s : MachineState) (total : j+remaining=N) (pc : s.pc=0) (inv : Inv j s) :
    ∃ (t : ℕ) (f : MachineState),execute (program body) t s=some f ∧ Halted (program body) f ∧
      Done f ∧ t≤remaining*(K+3)+2 := by
  induction remaining generalizing j s with
  | zero =>
    have := cap j s inv
    omega
  | succ rem ih =>
    by_cases zero : s.indices 114013=0
    · exact ⟨2,exitState body s,stop_guard body s pc zero,exit_halts body s,done_at_zero j s inv zero,by omega⟩
    · obtain ⟨t,f,run,halt,tc,next⟩:=update j s inv zero
      obtain ⟨u,last,eu,hu,ok,uc⟩:=ih (j+1) (ready f) (by omega) rfl next
      have ex:=positive_round body s f pc zero run halt
      refine ⟨_,last,run_follow ex eu,hu,ok,?_⟩
      rw [Nat.succ_mul]
      omega
#print axioms bounded_execution
#print axioms positive_round
end NLARootTerminalLoop
end
