module

public import SpectralRegularisation.Implementation.RootBatchDispatchWork

@[expose] public section

/-! The row collector enters its copy kernel only while there is a free
slot and the current stored squared score strictly exceeds the squared
threshold. Addresses and the comparison are charged machine instructions. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation

def stopPC (body : Program) := 6+body.length
def guardHead (body : Program) : Program := [
  .indexBranchLT 130860 130851 1 (stopPC body),.indexMul 130890 130863 130861 2,
  .indexAdd 130891 130854 130890 3,.read 7 130891 4,.mul 9 114001 114001 5,
  .branchLT 9 7 6 (stopPC body)]
def guardCode (body : Program) := embedProgram (guardHead body) body [.halt] .halt

def word (a : MachineState) := a.memory (a.indices 130854+a.indices 130863*a.indices 130861)
def room (a : MachineState) : Prop := a.indices 130860<a.indices 130851
def marked (a : MachineState) : Prop := a.registers 114001^2<word a

def checkedState (a : MachineState) (pc : ℕ) : MachineState :=
  {a with pc:=pc
          indices:=Function.update (Function.update a.indices 130890 (a.indices 130863*a.indices 130861))
            130891 (a.indices 130854+a.indices 130863*a.indices 130861)
          registers:=Function.update (Function.update a.registers 7 (word a)) 9 (a.registers 114001^2)}

theorem checked_index (a : MachineState) (pc i : ℕ) (h : i≠130890) (h' : i≠130891) :
    (checkedState a pc).indices i=a.indices i := by simp [checkedState,h,h']

theorem checked_real (a : MachineState) (pc i : ℕ) (h : i≠7) (h' : i≠9) :
    (checkedState a pc).registers i=a.registers i := by simp [checkedState,h,h']

theorem stop_halted (body : Program) (s : MachineState) (pc : s.pc=stopPC body) : Halted (guardCode body) s := by
  have length : (guardHead body++body.map (relocateInstruction (guardHead body).length .halt)).length=stopPC body:=by
    simp [guardHead,stopPC];omega
  have h:=instruction_at_prefix (guardHead body++body.map (relocateInstruction (guardHead body).length .halt)) [] .halt
  rw [length] at h
  simpa only [Halted,guardCode,embedProgram,List.append_assoc,pc] using h

theorem guard_full (body : Program) (s : MachineState) (no : ¬room s) :
    execute (guardCode body) 1 {s with pc:=0}=some {s with pc:=stopPC body} ∧
    Halted (guardCode body) {s with pc:=stopPC body} := by
  refine ⟨?_,stop_halted _ _ rfl⟩
  unfold room at no
  simp [execute,step,guardCode,guardHead,embedProgram,no]

theorem guard_branch (body : Program) (s : MachineState) (space : room s) :
    execute (guardCode body) 6 {s with pc:=0}=
      some (checkedState s (if s.registers 114001^2<word s then 6 else stopPC body)) := by
  unfold room at space
  by_cases flag : s.registers 114001^2<word s <;>
    simp [execute,step,guardCode,guardHead,embedProgram,checkedState,space,word,pow_two] at flag ⊢

theorem guard_no (body : Program) (s : MachineState) (space : room s) (no : ¬marked s) :
    execute (guardCode body) 6 {s with pc:=0}=some (checkedState s (stopPC body)) ∧
    Halted (guardCode body) (checkedState s (stopPC body)) := by
  refine ⟨?_,stop_halted _ _ rfl⟩
  unfold marked at no
  simpa only [ite_eq_right no] using guard_branch body s space

theorem guard_yes {body : Program} {s f : MachineState} {t : ℕ} (space : room s) (yes : marked s)
    (ex : execute body t (checkedState s 0)=some f) (halt : Halted body f) :
    execute (guardCode body) (6+t) {s with pc:=0}=some (relocateState 6 f) ∧
      Halted (guardCode body) (relocateState 6 f) := by
  have entry : execute (guardCode body) 6 {s with pc:=0}=some (checkedState s 6):=by
    unfold marked at yes
    simpa only [ite_eq_left yes] using guard_branch body s space
  have start : relocateState (guardHead body).length (checkedState s 0)=checkedState s 6:=rfl
  constructor
  · rw [execute_add,entry,Option.bind_some]
    have run:=embedProgram_execute (guardHead body) body [.halt] .halt t (checkedState s 0) f ex
    rwa [start] at run
  · exact embedProgram_halt_target (guardHead body) body [.halt] .halt f halt

end NLARootBatch.Gather
end
