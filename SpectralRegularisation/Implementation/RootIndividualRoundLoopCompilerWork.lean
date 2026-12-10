module

public import SpectralRegularisation

@[expose] public section
/-! The branch compiler follows RootTerminalLoopCompilerWork. Here a round continues exactly when the dispatch word is one. Both exit paths take three instructions. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualLoop
open DeterministicSpectralRegularisation

def head (body : Program) : Program :=
  [.indexLiteral 6 1 1,.indexBranchLT 114016 6 3 2,
   .indexBranchLT 6 114016 (4+body.length) 4,.indexLiteral 6 1 (4+body.length)]

def program (body : Program) : Program :=
  embedProgram (head body) body [.halt] (.indexLiteral 6 1 0)

def ready (s : MachineState) : MachineState :=
  {s with pc:=0,indices:=Function.update s.indices 6 1}

def exitState (body : Program) (s : MachineState) : MachineState :=
  {ready s with pc:=4+body.length}

theorem head_length (body : Program) : (head body).length=4 := rfl

theorem exit_halts (body : Program) (s : MachineState) :
    Halted (program body) (exitState body s) := by
  have g:=instruction_at_prefix ((head body)++body.map (relocateInstruction 4 (.indexLiteral 6 1 0))) [] .halt
  simpa only [Halted,program,embedProgram,exitState,head_length,List.length_append,List.length_map,List.append_assoc,List.append_nil] using g

theorem stop_guard (body : Program) (s : MachineState) (pc : s.pc=0) (stop : s.indices 114016≠1) :
    execute (program body) 3 s=some (exitState body s) := by
  have a : (program body)[0]?=some (.indexLiteral 6 1 1):=rfl
  have b : (program body)[1]?=some (.indexBranchLT 114016 6 3 2):=rfl
  have c : (program body)[2]?=some (.indexBranchLT 6 114016 (4+body.length) 4):=rfl
  have d : (program body)[3]?=some (.indexLiteral 6 1 (4+body.length)):=rfl
  by_cases small : s.indices 114016<1
  · simp [execute,step,pc,a,b,d,ready,exitState,Function.update_apply,small]
  · have large : 1<s.indices 114016:=by omega
    simp [execute,step,pc,a,b,c,ready,exitState,Function.update_apply,small,large]

theorem positive_guard (body : Program) (s : MachineState) (pc : s.pc=0) (one : s.indices 114016=1) :
    execute (program body) 3 s=some (relocateState 4 (ready s)) := by
  have a : (program body)[0]?=some (.indexLiteral 6 1 1):=rfl
  have b : (program body)[1]?=some (.indexBranchLT 114016 6 3 2):=rfl
  have c : (program body)[2]?=some (.indexBranchLT 6 114016 (4+body.length) 4):=rfl
  simp [execute,step,pc,a,b,c,ready,relocateState,Function.update_apply,one]

private theorem run_follow {p : Program} {s f g : MachineState} {t u : ℕ}
    (ht : execute p t s=some f) (hu : execute p u f=some g) : execute p (t+u) s=some g := by
  rw [execute_add, ht, Option.bind_some, hu]

theorem positive_round (body : Program) (s f : MachineState) {t : ℕ} (pc : s.pc=0) (nonzero : s.indices 114016=1)
    (run : execute body t (ready s)=some f) (halt : Halted body f) :
    execute (program body) ((3+t)+1) s=some (ready f) := by
  have first:=positive_guard body s pc nonzero
  have inside:=embedProgram_execute (head body) body [.halt] (.indexLiteral 6 1 0) t (ready s) f run
  have fetch:=embedProgram_halt_target (head body) body [.halt] (.indexLiteral 6 1 0) f halt
  rw [head_length] at inside fetch
  change execute (program body) t (relocateState 4 (ready s))=some (relocateState 4 f) at inside
  change (program body)[4+f.pc]?=some (.indexLiteral 6 1 0) at fetch
  have back : execute (program body) 1 (relocateState 4 f)=some (ready f):=by simp [execute,step,fetch,ready,relocateState]
  exact run_follow (run_follow first inside) back

end NLARootIndividualLoop
end
