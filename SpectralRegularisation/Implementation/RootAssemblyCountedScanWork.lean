module


public import SpectralRegularisation.Implementation.RootAssemblyPrivateRunWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyCountedScan
open DeterministicSpectralRegularisation

def guard (ctr bound : ℕ) (p : Program) : Program := [.indexBranchLT ctr bound 1 (1+p.length)]

def loopCode (ctr bound : ℕ) (p : Program) : Program :=
  embedProgram (guard ctr bound p) p [.halt] (.copy 0 0 0)

def view (s : MachineState) := {s with pc:=0}

theorem one {ctr bound t : ℕ} (p : Program) (s f : MachineState)
    (test : s.indices ctr<s.indices bound) (ex : execute p t (view s)=some f) (h : Halted p f) :
    execute (loopCode ctr bound p) (1+t+1) (view s)=some (view f) := by
  let code:=loopCode ctr bound p
  have br : execute code 1 (view s)=some (relocateState 1 (view s)):=by
    simp [execute,step,code,loopCode,embedProgram,guard,view,relocateState,test]
  have middle:=embedProgram_execute (guard ctr bound p) p [.halt] (.copy 0 0 0) t (view s) f ex
  have fetch:=embedProgram_halt_target (guard ctr bound p) p [.halt] (.copy 0 0 0) f h
  have last : execute code 1 (relocateState 1 f)=some (view f):=by
    change code[1+f.pc]?=some (.copy 0 0 0) at fetch
    simp [execute,step,fetch,view,relocateState,Function.update_eq_self]
  rw [execute_add,execute_add,br,Option.bind_some]
  change ((execute code t (relocateState 1 (view s))).bind (execute code 1))=_
  rw [show execute code t (relocateState 1 (view s))=some (relocateState 1 f) from middle,Option.bind_some,last]

theorem done {ctr bound : ℕ} (p : Program) (s : MachineState) (stop : s.indices bound≤s.indices ctr) :
    let f:={s with pc:=1+p.length}
    execute (loopCode ctr bound p) 1 (view s)=some f ∧ Halted (loopCode ctr bound p) f := by
  intro f
  constructor
  · simp [execute,step,loopCode,embedProgram,guard,view,f,show ¬s.indices ctr<s.indices bound by omega]
  · change ((guard ctr bound p ++ p.map (relocateInstruction 1 (.copy 0 0 0)))++[Instruction.halt])[1+p.length]?=_
    rw [List.getElem?_append_right (by simp [guard])]
    simp [guard,Nat.add_comm]

theorem bounded (ctr bound finish budget : ℕ) (p : Program) (I : ℕ→MachineState→Prop)
    (absPc : ∀ i s pc,I i s → I i {s with pc:=pc})
    (words : ∀ i s,I i s → s.indices ctr=i ∧ s.indices bound=finish)
    (body : ∀ i s,i<finish → I i s → ∃ t f,execute p t (view s)=some f ∧ Halted p f ∧ t≤budget ∧ I (i+1) f)
    (left i : ℕ) (s : MachineState) (endN : i+left=finish) (inv : I i s) :
    ∃ t f,execute (loopCode ctr bound p) t (view s)=some f ∧ Halted (loopCode ctr bound p) f ∧
      t≤left*(budget+2)+1 ∧ I finish f := by
  induction left generalizing i s with
  | zero =>
    have eq : i=finish:=by omega
    obtain ⟨c,b⟩:=words i s inv
    have d:=done p s (by omega : s.indices bound≤s.indices ctr)
    exact ⟨1,_,d.1,d.2,by simp,absPc _ s _ (eq ▸ inv)⟩
  | succ left ih =>
    have lt : i<finish:=by omega
    obtain ⟨c,b⟩:=words i s inv
    obtain ⟨t,f,ex,h,ct,di⟩:=body i s lt inv
    obtain ⟨u,last,eu,hu,cu,fin⟩:=ih (i+1) f (by omega) di
    have e:=one p s f (by omega : s.indices ctr<s.indices bound) ex h
    refine ⟨1+t+1+u,last,?_,hu,?_,fin⟩
    · rw [execute_add,e,Option.bind_some,eu]
    · rw [Nat.succ_mul];omega

end NLARootAssemblyCountedScan
end
