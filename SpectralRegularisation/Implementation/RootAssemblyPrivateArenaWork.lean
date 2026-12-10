module


public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace NLARootAssemblyPrivateArena
open DeterministicSpectralRegularisation

/-- Each invocation owns one of four register classes. The low 32 registers
remain available to the caller. A virtual memory word i occupies offset+4*i.
This extends the deterministic two-step LiteralMemoryShift simulator. -/
def bank (lane : Fin 4) (i : ℕ) : ℕ := 32+4*i+lane.val

def address (lane : Fin 4) : Instruction → ℕ
  | .read _ a _ | .write a _ _ => bank lane a
  | _ => 0

def first (lane : Fin 4) (pc : ℕ) : Instruction → Instruction
  | .halt => .halt
  | i => .indexMul 1 2 (address lane i) (3*pc+1)

def middle (pc : ℕ) : Instruction := .indexAdd 1 0 1 (3*pc+2)

def lastStep (lane : Fin 4) : Instruction → Instruction
  | .literal d q j => .literal (bank lane d) q (3*j)
  | .copy d a j => .copy (bank lane d) (bank lane a) (3*j)
  | .add d a b j => .add (bank lane d) (bank lane a) (bank lane b) (3*j)
  | .sub d a b j => .sub (bank lane d) (bank lane a) (bank lane b) (3*j)
  | .mul d a b j => .mul (bank lane d) (bank lane a) (bank lane b) (3*j)
  | .div d a b j => .div (bank lane d) (bank lane a) (bank lane b) (3*j)
  | .branchLT a b j k => .branchLT (bank lane a) (bank lane b) (3*j) (3*k)
  | .branchEQ a b j k => .branchEQ (bank lane a) (bank lane b) (3*j) (3*k)
  | .read d _ j => .read (bank lane d) 1 (3*j)
  | .write _ a j => .write 1 (bank lane a) (3*j)
  | .indexLiteral d v j => .indexLiteral (bank lane d) v (3*j)
  | .indexAdd d a b j => .indexAdd (bank lane d) (bank lane a) (bank lane b) (3*j)
  | .indexSub d a b j => .indexSub (bank lane d) (bank lane a) (bank lane b) (3*j)
  | .indexMul d a b j => .indexMul (bank lane d) (bank lane a) (bank lane b) (3*j)
  | .indexBranchLT a b j k => .indexBranchLT (bank lane a) (bank lane b) (3*j) (3*k)
  | .indexToReal d a j => .indexToReal (bank lane d) (bank lane a) (3*j)
  | .halt => .halt


def instructions (lane : Fin 4) (pc : ℕ) : Program → Program
  | [] => []
  | i::tail => first lane pc i :: middle pc :: lastStep lane i :: instructions lane (pc+1) tail

theorem fetch (lane : Fin 4) (p : Program) (pc t : ℕ) (i : Instruction) (h : p[t]?=some i) :
    (instructions lane pc p)[3*t]?=some (first lane (pc+t) i) ∧
    (instructions lane pc p)[3*t+1]?=some (middle (pc+t)) ∧
    (instructions lane pc p)[3*t+2]?=some (lastStep lane i) := by
  induction p generalizing pc t with
  | nil => simp at h
  | cons a xs ih =>
    cases t with
    | zero => simp at h;subst i;simp [instructions]
    | succ t =>
      have := ih (pc+1) t (by simpa using h)
      have hpc : pc+(t+1)=pc+1+t := by omega
      simpa only [Nat.mul_succ,show 3*t+3=3*t+1+1+1 from rfl,
        instructions,List.getElem?_cons_succ,hpc] using this

structure Sim (lane : Fin 4) (base : ℕ) (original : ℕ→ℝ) (s t : MachineState) : Prop where
  pc : t.pc=3*s.pc
  offset : t.indices 0=base
  stride : t.indices 2=4
  regs : ∀ i,t.registers (bank lane i)=s.registers i
  idx : ∀ i,t.indices (bank lane i)=s.indices i
  memory : ∀ i,t.memory (base+4*i)=s.memory i
  outside : ∀ a,(∀ i,base+4*i≠a) → t.memory a=original a

@[simp] theorem bank_ne_zero (l : Fin 4) (i : ℕ) : bank l i≠0 := by unfold bank;omega
@[simp] theorem bank_ne_one (l : Fin 4) (i : ℕ) : bank l i≠1 := by unfold bank;omega
@[simp] theorem bank_ne_two (l : Fin 4) (i : ℕ) : bank l i≠2 := by unfold bank;omega
@[simp] theorem zero_ne_bank (l : Fin 4) (i : ℕ) : 0≠bank l i := (bank_ne_zero l i).symm
@[simp] theorem one_ne_bank (l : Fin 4) (i : ℕ) : 1≠bank l i := (bank_ne_one l i).symm
@[simp] theorem two_ne_bank (l : Fin 4) (i : ℕ) : 2≠bank l i := (bank_ne_two l i).symm
@[simp] theorem bank_eq (l : Fin 4) (i j : ℕ) : bank l i=bank l j ↔ i=j := by unfold bank;omega
@[simp] theorem addr_eq (b a i : ℕ) : b+4*a=b+4*i ↔ a=i := by omega
@[simp] theorem updated_bank (l : Fin 4) {α : Type} (f g : ℕ→α) (d : ℕ) (v : α) (i : ℕ)
    (h : ∀ a,f (bank l a)=g a) :
    Function.update f (bank l d) v (bank l i)=Function.update g d v i := by
  by_cases e : i=d <;> simp [e,Function.update_apply,h]
@[simp] theorem updated_memory (f g : ℕ→ℝ) (k a : ℕ) (v : ℝ) (i : ℕ)
    (h : ∀ j,f (k+4*j)=g j) :
    Function.update f (k+4*a) v (k+4*i)=Function.update g a v i := by
  by_cases e : i=a <;> simp [e,Function.update_apply,h]

theorem simulate_step (l : Fin 4) {offset : ℕ} {old : ℕ→ℝ} (p : Program) (s t u : MachineState)
    (h : Sim l offset old s t) (hs : step p s=some u) :
    ∃ v,execute (instructions l 0 p) 3 t=some v ∧ Sim l offset old u v := by
  classical
  have outsideWrite (j : ℕ) (v : ℝ) : ∀ a,(∀ i,offset+4*i≠a) →
      Function.update t.memory (offset+4*j) v a=old a := by
    intro a ha
    rw [Function.update_of_ne (ha j).symm]
    exact h.outside a ha
  cases hg : p[s.pc]? with
  | none => simp [step,hg] at hs
  | some i =>
    obtain ⟨h1,h2,h3⟩:=fetch l p 0 s.pc i hg
    rw [Nat.zero_add] at h1 h2
    cases i <;> simp [step,hg] at hs
    all_goals try contradiction
    all_goals first | (guard_hyp hs : _ ∧ _;obtain ⟨nz,hs⟩:=hs) | skip
    all_goals try subst u
    all_goals
      simp [execute,step,h.pc,h1,h2,h3,first,middle,lastStep,address,
        Function.update_self,Function.update_of_ne,h.regs,h.idx,h.offset,h.stride,h.memory, *]
      try split
    all_goals try contradiction
    all_goals first | refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ | skip
    all_goals first | exact outsideWrite _ _ | exact h.outside | exact h.memory | exact h.idx | exact h.regs |
      (intros; simp (disch := omega) [Function.update_apply,apply_ite,ite_apply,h.offset,h.stride,h.idx,h.regs,h.memory,h.outside, *] <;> split <;> simp_all) |
      (simp (disch := omega) [Function.update_apply,apply_ite,ite_apply,h.offset,h.stride,h.idx,h.regs,h.memory,h.outside, *] <;> split <;> simp_all)
theorem simulate_execute (l : Fin 4) {k : ℕ} {old : ℕ→ℝ} (p : Program) (ticks : ℕ) (s t u : MachineState)
    (h : Sim l k old s t) (he : execute p ticks s=some u) :
    ∃ v, execute (instructions l 0 p) (3*ticks) t=some v ∧ Sim l k old u v := by
  induction ticks generalizing s t with
  | zero =>
    change some s=some u at he
    cases he
    exact ⟨t,rfl,h⟩
  | succ ticks ih =>
    cases hg : step p s with
    | none => simp [execute,hg] at he
    | some next =>
      obtain ⟨middle,heM,hM⟩:=simulate_step l p s t next h hg
      obtain ⟨v,heV,hV⟩:=ih next middle hM (by simpa [execute,hg] using he)
      refine ⟨v,?_,hV⟩
      rw [show 3*(ticks+1)=3+3*ticks by omega,execute_add,heM,Option.bind_some,heV]

theorem simulate_halted (l : Fin 4) {k : ℕ} {old : ℕ→ℝ} (p : Program) (s t : MachineState)
    (h : Sim l k old s t) (hh : Halted p s) : Halted (instructions l 0 p) t := by
  have f:=(fetch l p 0 s.pc .halt hh).1
  simpa only [Halted,h.pc,Nat.zero_add,first] using f

end NLARootAssemblyPrivateArena
end
