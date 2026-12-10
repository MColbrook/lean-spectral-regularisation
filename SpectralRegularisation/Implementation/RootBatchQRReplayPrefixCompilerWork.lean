module

public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReplayLoop
open DeterministicSpectralRegularisation

/-- Adapted from NLARootMixedQR.columnGuard in RootAssemblyQRColumnLoopCompilerWork. The limit is the group-start rank in natural register 178170. A fixed guard tests the actual prior rank and dimension. Both the guard
and the return jump preserve every RAM word and register. The embedding proof
uses the same relocation lemmas as RootIndividualRoundLoopCompilerWork. -/
def columnGuard (body:Program):Program:=[.indexBranchLT 178101 178170 1 (1+body.length)]
def columnLoop (body:Program):Program:=embedProgram (columnGuard body) body [.halt] (.indexBranchLT 178170 178170 0 0)

theorem column_guard_exit (body:Program) (s:MachineState) (pc:s.pc=0) (done:¬s.indices 178101<s.indices 178170):
    execute (columnLoop body) 1 s=some {s with pc:=1+body.length} ∧ Halted (columnLoop body) {s with pc:=1+body.length}:=by
  have entry:(columnLoop body)[0]?=some (.indexBranchLT 178101 178170 1 (1+body.length)):=rfl
  have endp:=instruction_at_prefix ((columnGuard body)++body.map (relocateInstruction 1 (.indexBranchLT 178170 178170 0 0))) [] .halt
  refine ⟨by simp [execute,step,pc,entry,done],?_⟩
  simpa only [Halted,columnLoop,embedProgram,columnGuard,List.length_append,List.length_map,List.length_cons,
    List.length_nil,zero_add,List.append_assoc,List.append_nil] using endp

theorem execute_column_iteration (body:Program) (s f:MachineState) (t:ℕ) (pc:s.pc=0)
    (go:s.indices 178101<s.indices 178170) (run:execute body t s=some f) (halt:Halted body f):
    execute (columnLoop body) (1+t+1) s=some {f with pc:=0}:=by
  have entry:(columnLoop body)[0]?=some (.indexBranchLT 178101 178170 1 (1+body.length)):=rfl
  have head:execute (columnLoop body) 1 s=some (relocateState 1 s):=by simp [execute,step,pc,entry,go,relocateState]
  have inside:=embedProgram_execute (columnGuard body) body [.halt] (.indexBranchLT 178170 178170 0 0) t s f run
  change execute (columnLoop body) t (relocateState 1 s)=some (relocateState 1 f) at inside
  have back:=embedProgram_halt_target (columnGuard body) body [.halt] (.indexBranchLT 178170 178170 0 0) f halt
  change (columnLoop body)[1+f.pc]?=some (.indexBranchLT 178170 178170 0 0) at back
  have last:execute (columnLoop body) 1 (relocateState 1 f)=some {f with pc:=0}:=by simp [execute,step,relocateState,back]
  rw [execute_add,execute_add,head,Option.bind_some,inside,Option.bind_some,last]

/-- A uniform compiled loop over the live rank. C is a cumulative budget.
Each caller must supply a real halted body execution from that very state. -/
theorem run_column_loop (body:Program) (n:ℕ) (Inv:ℕ→MachineState→Prop) (C:ℕ→ℕ)
    (ports:∀ k s,Inv k s → s.indices 178101=k ∧ s.indices 178170=n)
    (advance:∀ k s,k<n → Inv k s → s.pc=0 →
      ∃ (t:ℕ) (f:MachineState),execute body t s=some f ∧ Halted body f ∧ Inv (k+1) {f with pc:=0} ∧ C k+t+2≤C (k+1))
    (remaining k:ℕ) (s:MachineState) (total:k+remaining=n) (pc:s.pc=0) (before:Inv k s):
    ∃ (t:ℕ) (last:MachineState),execute (columnLoop body) t s=some {last with pc:=1+body.length} ∧
      Halted (columnLoop body) {last with pc:=1+body.length} ∧ Inv n last ∧ C k+t≤C n+1:=by
  induction remaining generalizing k s with
  | zero =>
    have kEq:k=n:=by omega
    subst k
    obtain ⟨rank,dim⟩:=ports n s before
    obtain ⟨run,halt⟩:=column_guard_exit body s pc (by rw [rank,dim];omega)
    exact ⟨1,s,run,halt,before,le_rfl⟩
  | succ r ih =>
    have kn:k<n:=by omega
    obtain ⟨t,f,ex,hh,next,price⟩:=advance k s kn before pc
    obtain ⟨rank,dim⟩:=ports k s before
    have iter:=execute_column_iteration body s f t pc (by rw [rank,dim];exact kn) ex hh
    obtain ⟨u,last,tail,halt,cert,cost⟩:=ih (k+1) {f with pc:=0} (by omega) rfl next
    exact ⟨1+t+1+u,last,by rw [execute_add,iter,Option.bind_some,tail],halt,cert,by omega⟩
end NLARootBatch.ReplayLoop
end

