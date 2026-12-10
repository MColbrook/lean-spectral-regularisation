module

public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NLALiteralMemoryShift

open DeterministicSpectralRegularisation

/-- Registers 0 and 1 of the outer machine hold the address offset and temporary
effective address. Both register banks of the simulated machine start at 32. -/
def bank (i : ℕ) : ℕ := i+32

def address : Instruction → ℕ
  | .read _ a _ | .write a _ _ => bank a
  | _ => 0

def first (pc : ℕ) : Instruction → Instruction
  | .halt => .halt
  | i => .indexAdd 1 0 (address i) (2*pc+1)

def second : Instruction → Instruction
  | .literal d q j => .literal (bank d) q (2*j)
  | .copy d a j => .copy (bank d) (bank a) (2*j)
  | .add d a b j => .add (bank d) (bank a) (bank b) (2*j)
  | .sub d a b j => .sub (bank d) (bank a) (bank b) (2*j)
  | .mul d a b j => .mul (bank d) (bank a) (bank b) (2*j)
  | .div d a b j => .div (bank d) (bank a) (bank b) (2*j)
  | .branchLT a b j k => .branchLT (bank a) (bank b) (2*j) (2*k)
  | .branchEQ a b j k => .branchEQ (bank a) (bank b) (2*j) (2*k)
  | .read d _ j => .read (bank d) 1 (2*j)
  | .write _ a j => .write 1 (bank a) (2*j)
  | .indexLiteral d v j => .indexLiteral (bank d) v (2*j)
  | .indexAdd d a b j => .indexAdd (bank d) (bank a) (bank b) (2*j)
  | .indexSub d a b j => .indexSub (bank d) (bank a) (bank b) (2*j)
  | .indexMul d a b j => .indexMul (bank d) (bank a) (bank b) (2*j)
  | .indexBranchLT a b j k => .indexBranchLT (bank a) (bank b) (2*j) (2*k)
  | .indexToReal d a j => .indexToReal (bank d) (bank a) (2*j)
  | .halt => .halt

def instructions (pc : ℕ) : Program → Program
  | [] => []
  | i::tail => first pc i::second i::instructions (pc+1) tail

theorem fetch (p : Program) (pc t : ℕ) (i : Instruction) (h : p[t]?=some i) :
    (instructions pc p)[2*t]?=some (first (pc+t) i) ∧
    (instructions pc p)[2*t+1]?=some (second i) := by
  induction p generalizing pc t with
  | nil => simp at h
  | cons a xs ih =>
    cases t with
    | zero => simp at h;subst i;simp [instructions]
    | succ t =>
      have := ih (pc+1) t (by simpa using h)
      have hpc : pc+(t+1)=pc+1+t := by omega
      simpa only [Nat.mul_succ,show 2*t+2=2*t+1+1 from rfl,
        instructions,List.getElem?_cons_succ,hpc] using this

structure Sim (offset : ℕ) (original : ℕ → ℝ) (s t : MachineState) : Prop where
  pc : t.pc=2*s.pc
  base : t.indices 0=offset
  regs : ∀ i,t.registers (bank i)=s.registers i
  idx : ∀ i,t.indices (bank i)=s.indices i
  memory : ∀ i,t.memory (offset+i)=s.memory i
  memoryBelow : ∀ i,i<offset → t.memory i=original i

@[simp] theorem bank_ne_zero (i : ℕ) : bank i ≠ 0 := by simp [bank]
@[simp] theorem bank_ne_one (i : ℕ) : bank i ≠ 1 := by unfold bank;omega
@[simp] theorem zero_ne_bank (i : ℕ) : 0 ≠ bank i := (bank_ne_zero i).symm
@[simp] theorem bank_eq (i j : ℕ) : bank i=bank j ↔ i=j := by simp [bank]
@[simp] theorem updated_bank {α : Type} (f g : ℕ→α) (d : ℕ) (v : α) (i : ℕ)
    (h : ∀ a,f (bank a)=g a) :
    Function.update f (bank d) v (bank i)=Function.update g d v i := by
  by_cases e : i=d <;> simp [e,Function.update_apply,h]
@[simp] theorem updated_memory (f g : ℕ→ℝ) (k a : ℕ) (v : ℝ) (i : ℕ)
    (h : ∀ j,f (k+j)=g j) :
    Function.update f (k+a) v (k+i)=Function.update g a v i := by
  by_cases e : i=a <;> simp [e,Function.update_apply,h]

def middle (i : Instruction) (s t : MachineState) : MachineState :=
  {t with pc:=2*s.pc+1,indices:=Function.update t.indices 1 (t.indices 0+t.indices (address i))}

theorem simulate_step {offset : ℕ} {old : ℕ→ℝ} (p : Program) (s t u : MachineState)
    (h : Sim offset old s t) (hs : step p s=some u) :
    ∃ v, execute (instructions 0 p) 2 t=some v ∧ Sim offset old u v := by
  classical
  cases hg : p[s.pc]? with
  | none => simp [step,hg] at hs
  | some i =>
    obtain ⟨h1,h2⟩:=fetch p 0 s.pc i hg
    rw [Nat.zero_add] at h1
    cases i <;> simp [step,hg] at hs
    all_goals try contradiction
    all_goals first | (guard_hyp hs : _ ∧ _;obtain ⟨nz,hs⟩:=hs) | skip
    all_goals try subst u
    all_goals
      simp [execute,step,h.pc,h1,h2,first,second,address,
        Function.update_self,Function.update_of_ne,bank_ne_zero,bank_ne_one,zero_ne_bank,
        h.regs,h.idx,h.base,h.memory, *] 
      try split
    all_goals try contradiction
    all_goals
      first | refine ⟨?_,?_,?_,?_,?_,?_⟩ | skip
    all_goals
      first | exact h.memoryBelow | exact h.memory | exact h.idx | exact h.regs |
        (intros; simp (disch := omega) [Function.update_apply,apply_ite,ite_apply,h.base,h.idx,h.regs,h.memory,h.memoryBelow, *] <;> split <;> simp_all) |
        (simp (disch := omega) [Function.update_apply,apply_ite,ite_apply,h.base,h.idx,h.regs,h.memory,h.memoryBelow, *] <;> split <;> simp_all)

theorem simulate_execute {k : ℕ} {old : ℕ→ℝ} (p : Program) (ticks : ℕ) (s t u : MachineState)
    (h : Sim k old s t) (he : execute p ticks s=some u) :
    ∃ v, execute (instructions 0 p) (2*ticks) t=some v ∧ Sim k old u v := by
  induction ticks generalizing s t with
  | zero =>
    change some s=some u at he
    cases he
    exact ⟨t,rfl,h⟩
  | succ ticks ih =>
    cases hg : step p s with
    | none => simp [execute,hg] at he
    | some next =>
      obtain ⟨middle,heM,hM⟩:=simulate_step p s t next h hg
      obtain ⟨v,heV,hV⟩:=ih next middle hM (by simpa [execute,hg] using he)
      refine ⟨v,?_,hV⟩
      rw [show 2*(ticks+1)=2+2*ticks by omega,execute_add,heM,Option.bind_some,heV]

theorem simulate_halted {k : ℕ} {old : ℕ→ℝ} (p : Program) (s t : MachineState)
    (h : Sim k old s t) (hh : Halted p s) : Halted (instructions 0 p) t := by
  have f:=(fetch p 0 s.pc .halt hh).1
  simpa only [Halted,h.pc,Nat.zero_add,first] using f

theorem saved_dimension (p : Program) (pc : ℕ) : programKeepsIndex (instructions pc p) 30 := by
  induction p generalizing pc with
  | nil => rfl
  | cons i tail ih =>
    have h:=ih (pc+1)
    unfold programKeepsIndex at *
    simp only [instructions,List.all_cons,h,Bool.and_true]
    cases i <;> simp (disch := omega) [first,second,Instruction.indexDestination,bank]

end NLALiteralMemoryShift
end
