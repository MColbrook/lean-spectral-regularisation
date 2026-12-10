module

public import SpectralRegularisation.Implementation.RootAssemblyPositiveOrderForkWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyThresholdFork
open DeterministicSpectralRegularisation

/-- The same three-instruction order test as `NLARootAssemblyOrderFork`, with a configurable cutoff. -/
def head (limit:ℕ) (small : Program) : Program :=
  [.indexLiteral 7 limit 1,.indexBranchLT 0 7 2 3,.indexLiteral 7 0 4,.indexLiteral 7 0 (4+small.length)]

def before (limit:ℕ) (small : Program) := head limit small ++ small.map (relocateInstruction 4 .halt)

def branch (limit:ℕ) (small large : Program) := embedProgram (before limit small) large [] .halt

theorem before_length (limit:ℕ) (p : Program) : (before limit p).length=4+p.length := by simp [before,head];omega

theorem small_shape (limit:ℕ) (p q : Program) :
    branch limit p q=embedProgram (head limit p) p (q.map (relocateInstruction (4+p.length) .halt)) .halt := by
  unfold branch embedProgram
  rw [before_length]
  simp only [before,List.append_nil,List.append_assoc]
  rfl

theorem enter (limit:ℕ) (p q : Program) (d : ℕ) (s : MachineState) (pc : s.pc=0) (dim : s.indices 0=d) (spare : s.indices 7=0) :
    execute (branch limit p q) 3 s=some (relocateState (if d<limit then 4 else 4+p.length) s) := by
  have guard : (branch limit p q)[0]?=some (.indexLiteral 7 limit 1) := rfl
  have test : (branch limit p q)[1]?=some (.indexBranchLT 0 7 2 3) := rfl
  have lo : (branch limit p q)[2]?=some (.indexLiteral 7 0 4) := rfl
  have hi : (branch limit p q)[3]?=some (.indexLiteral 7 0 (4+p.length)) := rfl
  have restore : Function.update (Function.update s.indices 7 limit) 7 0=s.indices := by
    funext j
    by_cases eq : j=7 <;> simp [eq,Function.update_apply,spare]
  by_cases ord : d<limit <;> simp [execute,step,pc,guard,test,lo,hi,relocateState,dim,ord,restore,
    Function.update_self,Function.update_of_ne (by decide : (0:ℕ)≠7)]

theorem for_small (limit:ℕ) (p q : Program) {s f : MachineState} {u : ℕ} (pc : s.pc=0) (dim : s.indices 0<limit)
    (spare : s.indices 7=0) (ex : execute p u s=some f) (hl : Halted p f) :
    execute (branch limit p q) (3+u) s=some (relocateState 4 f) ∧ Halted (branch limit p q) (relocateState 4 f) := by
  have e:=enter limit p q (s.indices 0) s pc rfl spare
  rw [if_pos dim] at e
  have r:=embedProgram_execute (head limit p) p (q.map (relocateInstruction (4+p.length) .halt)) .halt u s f ex
  have h:=embedProgram_halt_target (head limit p) p (q.map (relocateInstruction (4+p.length) .halt)) .halt f hl
  rw [←small_shape] at r h
  exact ⟨by rw [execute_add,e,Option.bind_some];exact r,h⟩

theorem for_large (limit:ℕ) (p q : Program) {s f : MachineState} {u : ℕ} (pc : s.pc=0) (dim : limit≤s.indices 0)
    (spare : s.indices 7=0) (ex : execute q u s=some f) (hl : Halted q f) :
    execute (branch limit p q) (3+u) s=some (relocateState (4+p.length) f) ∧ Halted (branch limit p q) (relocateState (4+p.length) f) := by
  have e:=enter limit p q (s.indices 0) s pc rfl spare
  rw [if_neg (Nat.not_lt.mpr dim)] at e
  have r:=embedProgram_execute (before limit p) q [] .halt u s f ex
  have h:=embedProgram_halt_target (before limit p) q [] .halt f hl
  rw [before_length] at r h
  exact ⟨by rw [execute_add,e,Option.bind_some];exact r,h⟩

end NLARootAssemblyThresholdFork
end
