module


public import SpectralRegularisation.Implementation.RootAssemblyPrivateReturnDecodeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyOrderFork
open DeterministicSpectralRegularisation

def head (small : Program) : Program :=
  [.indexLiteral 7 2 1,.indexBranchLT 0 7 2 3,.indexLiteral 7 0 4,.indexLiteral 7 0 (4+small.length)]

def before (small : Program) := head small ++ small.map (relocateInstruction 4 .halt)

def branch (small large : Program) := embedProgram (before small) large [] .halt

theorem before_length (p : Program) : (before p).length=4+p.length := by simp [before,head];omega

theorem small_shape (p q : Program) :
    branch p q=embedProgram (head p) p (q.map (relocateInstruction (4+p.length) .halt)) .halt := by
  unfold branch embedProgram
  rw [before_length]
  simp only [before,List.append_nil,List.append_assoc]
  rfl

theorem enter (p q : Program) (d : ℕ) (s : MachineState) (pc : s.pc=0) (dim : s.indices 0=d) (spare : s.indices 7=0) :
    execute (branch p q) 3 s=some (relocateState (if d<2 then 4 else 4+p.length) s) := by
  have guard : (branch p q)[0]?=some (.indexLiteral 7 2 1) := rfl
  have test : (branch p q)[1]?=some (.indexBranchLT 0 7 2 3) := rfl
  have lo : (branch p q)[2]?=some (.indexLiteral 7 0 4) := rfl
  have hi : (branch p q)[3]?=some (.indexLiteral 7 0 (4+p.length)) := rfl
  have restore : Function.update (Function.update s.indices 7 2) 7 0=s.indices := by
    funext j
    by_cases eq : j=7 <;> simp [eq,Function.update_apply,spare]
  by_cases ord : d<2 <;> simp [execute,step,pc,guard,test,lo,hi,relocateState,dim,ord,restore,
    Function.update_self,Function.update_of_ne (by decide : (0:ℕ)≠7)]

theorem for_small (p q : Program) {s f : MachineState} {u : ℕ} (pc : s.pc=0) (dim : s.indices 0<2)
    (spare : s.indices 7=0) (ex : execute p u s=some f) (hl : Halted p f) :
    execute (branch p q) (3+u) s=some (relocateState 4 f) ∧ Halted (branch p q) (relocateState 4 f) := by
  have e:=enter p q (s.indices 0) s pc rfl spare
  rw [if_pos dim] at e
  have r:=embedProgram_execute (head p) p (q.map (relocateInstruction (4+p.length) .halt)) .halt u s f ex
  have h:=embedProgram_halt_target (head p) p (q.map (relocateInstruction (4+p.length) .halt)) .halt f hl
  rw [←small_shape] at r h
  exact ⟨by rw [execute_add,e,Option.bind_some];exact r,h⟩

theorem for_large (p q : Program) {s f : MachineState} {u : ℕ} (pc : s.pc=0) (dim : 2≤s.indices 0)
    (spare : s.indices 7=0) (ex : execute q u s=some f) (hl : Halted q f) :
    execute (branch p q) (3+u) s=some (relocateState (4+p.length) f) ∧ Halted (branch p q) (relocateState (4+p.length) f) := by
  have e:=enter p q (s.indices 0) s pc rfl spare
  rw [if_neg (Nat.not_lt.mpr dim)] at e
  have r:=embedProgram_execute (before p) q [] .halt u s f ex
  have h:=embedProgram_halt_target (before p) q [] .halt f hl
  rw [before_length] at r h
  exact ⟨by rw [execute_add,e,Option.bind_some];exact r,h⟩

end NLARootAssemblyOrderFork
end
