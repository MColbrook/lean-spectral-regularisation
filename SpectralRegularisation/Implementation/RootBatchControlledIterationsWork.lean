module

public import SpectralRegularisation.Implementation.RootBatchPendingReserveWork
public import SpectralRegularisation.Implementation.RootBatchDispatchWork

@[expose] public section

/-! The batch controller tests the stored record count against k and the
fresh bad count against m. One completed body (including the physical
record append and new score scan) returns to both tests. No dummy scan
runs after either stop. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Iterate
open DeterministicSpectralRegularisation

def finish (body : Program) := 2+body.length
def header (body : Program) : Program :=
  [.indexBranchLT 130802 107710 1 (finish body),.indexBranchLT 107700 114013 2 (finish body)]
def code (body : Program) := embedProgram (header body) body [.halt] (.indexBranchLT 0 0 0 0)

theorem halted (body : Program) (s : MachineState) : Halted (code body) {s with pc:=finish body} := by
  have length : (header body++body.map (relocateInstruction (header body).length (.indexBranchLT 0 0 0 0))).length=finish body:=by
    simp [header,finish];omega
  have h:=instruction_at_prefix (header body++body.map (relocateInstruction (header body).length (.indexBranchLT 0 0 0 0))) [] .halt
  rw [length] at h
  simpa only [Halted,code,embedProgram,List.append_assoc] using h

theorem one_body {body : Program} {s f : MachineState} {t : ℕ}
    (room : s.indices 130802<s.indices 107710) (go : s.indices 107700<s.indices 114013)
    (ex : execute body t {s with pc:=0}=some f) (stop : Halted body f) :
    execute (code body) (2+t+1) {s with pc:=0}=some {f with pc:=0} := by
  have start : execute (code body) 2 {s with pc:=0}=some {s with pc:=2}:=by
    simp [execute,step,code,header,embedProgram,room,go]
  have e:=embedProgram_execute (header body) body [.halt] (.indexBranchLT 0 0 0 0) t {s with pc:=0} f ex
  have h:=embedProgram_halt_target (header body) body [.halt] (.indexBranchLT 0 0 0 0) f stop
  change execute (code body) t {s with pc:=2}=some (relocateState 2 f) at e
  change (code body)[(relocateState 2 f).pc]?=some (.indexBranchLT 0 0 0 0) at h
  rw [execute_add,execute_add,start,Option.bind_some,e,Option.bind_some]
  change (code body)[2+f.pc]?=some (.indexBranchLT 0 0 0 0) at h
  simp [execute,step,relocateState,h]

theorem loop_to_stop (body : Program) (K : ℕ) (credit : ℕ→ℕ) (inv : ℕ→MachineState→Prop)
    (advance : ∀ j a,j<K → a.indices 130802=j → a.indices 107710=K → a.indices 107700<a.indices 114013 →
      inv j a → ∃ t f,execute body t {a with pc:=0}=some f ∧ Halted body f ∧
        credit j+(2+t+1)≤credit (j+1) ∧ f.indices 130802=j+1 ∧ f.indices 107710=K ∧ inv (j+1) f)
    (remaining j : ℕ) (s : MachineState) (eq : j+remaining=K) (used : s.indices 130802=j)
    (cap : s.indices 107710=K) (initial : inv j s) :
    ∃ (q t : ℕ) (last : MachineState), j≤q ∧ q≤K ∧
      execute (code body) t {s with pc:=0}=some {last with pc:=finish body} ∧ Halted (code body) {last with pc:=finish body} ∧
      last.indices 130802=q ∧ last.indices 107710=K ∧ (q=K ∨ last.indices 114013≤last.indices 107700) ∧
      inv q last ∧ credit j+t≤credit q+2 := by
  induction remaining generalizing j s with
  | zero =>
    have atEnd : ¬s.indices 130802<s.indices 107710:=by omega
    refine ⟨j,1,s,le_rfl,by omega,?_,halted _ _,used,cap,Or.inl (by omega),initial,by omega⟩
    simp [execute,step,code,header,embedProgram,atEnd]
  | succ rem ih =>
    have room : s.indices 130802<s.indices 107710:=by omega
    by_cases go : s.indices 107700<s.indices 114013
    · obtain ⟨t,f,ex,h,ct,u,k,next⟩:=advance j s (by omega) used cap go initial
      have one:=one_body room go ex h
      obtain ⟨q,v,last,jq,qk,rest,ht,uq,ck,stop,done,clk⟩:=ih (j+1) f (by omega) u k next
      refine ⟨q,2+t+1+v,last,by omega,qk,?_,ht,uq,ck,stop,done,by omega⟩
      rw [execute_add,one,Option.bind_some];exact rest
    · refine ⟨j,2,s,le_rfl,by omega,?_,halted _ _,used,cap,Or.inr (by omega),initial,le_rfl⟩
      simp [execute,step,code,header,embedProgram,room,go]

end NLARootBatch.Iterate
end
