module

public import SpectralRegularisation

@[expose] public section

/-! Literal generic two-step memory-base compilation, with explicit
source-to-physical fetch correspondence for all seventeen opcodes. -/
noncomputable section
set_option autoImplicit false
namespace NLAMemoryBaseCompiler
open DeterministicSpectralRegularisation

def freshInstruction (base scratch : ℕ) : Instruction → Prop
  | .read _ a _ | .write a _ _ | .indexToReal _ a _ => a≠base ∧ a≠scratch
  | .indexLiteral d _ _ => d≠base ∧ d≠scratch
  | .indexAdd d a b _ | .indexSub d a b _ | .indexMul d a b _ =>
      d≠base ∧ d≠scratch ∧ a≠base ∧ a≠scratch ∧ b≠base ∧ b≠scratch
  | .indexBranchLT a b _ _ => a≠base ∧ a≠scratch ∧ b≠base ∧ b≠scratch
  | _ => True

def Fresh (base scratch : ℕ) (p : Program) : Prop :=
  base≠scratch ∧ ∀ instruction∈p,freshInstruction base scratch instruction

def block (base scratch pc : ℕ) (instruction : Instruction) : Program :=
  match instruction with
  | .literal d q j => [.indexLiteral scratch 0 (2*pc+1),.literal d q (2*j)]
  | .copy d a j => [.indexLiteral scratch 0 (2*pc+1),.copy d a (2*j)]
  | .add d a b j => [.indexLiteral scratch 0 (2*pc+1),.add d a b (2*j)]
  | .sub d a b j => [.indexLiteral scratch 0 (2*pc+1),.sub d a b (2*j)]
  | .mul d a b j => [.indexLiteral scratch 0 (2*pc+1),.mul d a b (2*j)]
  | .div d a b j => [.indexLiteral scratch 0 (2*pc+1),.div d a b (2*j)]
  | .branchLT a b j k => [.indexLiteral scratch 0 (2*pc+1),.branchLT a b (2*j) (2*k)]
  | .branchEQ a b j k => [.indexLiteral scratch 0 (2*pc+1),.branchEQ a b (2*j) (2*k)]
  | .read d a j => [.indexAdd scratch base a (2*pc+1),.read d scratch (2*j)]
  | .write a v j => [.indexAdd scratch base a (2*pc+1),.write scratch v (2*j)]
  | .indexLiteral d v j => [.indexLiteral scratch 0 (2*pc+1),.indexLiteral d v (2*j)]
  | .indexAdd d a b j => [.indexLiteral scratch 0 (2*pc+1),.indexAdd d a b (2*j)]
  | .indexSub d a b j => [.indexLiteral scratch 0 (2*pc+1),.indexSub d a b (2*j)]
  | .indexMul d a b j => [.indexLiteral scratch 0 (2*pc+1),.indexMul d a b (2*j)]
  | .indexBranchLT a b j k => [.indexLiteral scratch 0 (2*pc+1),.indexBranchLT a b (2*j) (2*k)]
  | .indexToReal d a j => [.indexLiteral scratch 0 (2*pc+1),.indexToReal d a (2*j)]
  | .halt => [.halt,.halt]

def compile (base scratch : ℕ) (p : Program) : Program :=
  p.zipIdx.flatMap (fun entry=>block base scratch entry.2 entry.1)


def compileFrom (base scratch start : ℕ) (p : Program) : Program :=
  (p.zipIdx start).flatMap (fun entry=>block base scratch entry.2 entry.1)

theorem block_length (base scratch pc : ℕ) (instruction : Instruction) :
    (block base scratch pc instruction).length=2 := by
  cases instruction <;> rfl

theorem compileFrom_nil (base scratch start : ℕ) : compileFrom base scratch start []=[] := by rfl

theorem compileFrom_cons (base scratch start : ℕ) (instruction : Instruction) (p : Program) :
    compileFrom base scratch start (instruction::p)=
      block base scratch start instruction++compileFrom base scratch (start+1) p := by
  simp [compileFrom,List.zipIdx_cons]

theorem compileFrom_length (base scratch start : ℕ) (p : Program) :
    (compileFrom base scratch start p).length=2*p.length := by
  induction p generalizing start with
  | nil => rfl
  | cons instruction p ih =>
    rw [compileFrom_cons,List.length_append,block_length,ih]
    simp only [List.length_cons]
    omega

theorem compile_length (base scratch : ℕ) (p : Program) :
    (compile base scratch p).length=2*p.length := compileFrom_length base scratch 0 p

theorem block_append_head (base scratch pc bit : ℕ) (instruction : Instruction) (tail : Program)
    (hBit : bit<2) : (block base scratch pc instruction++tail)[bit]?=(block base scratch pc instruction)[bit]? := by
  have hCases : bit=0 ∨ bit=1 := by omega
  rcases hCases with rfl|rfl <;> cases instruction <;> rfl

theorem block_append_skip (base scratch pc offset : ℕ) (instruction : Instruction) (tail : Program) :
    (block base scratch pc instruction++tail)[offset+2]?=tail[offset]? := by
  rw [show offset+2=Nat.succ (Nat.succ offset) by omega]
  cases instruction <;> rfl

theorem compileFrom_fetch (base scratch start : ℕ) (p : Program) (k bit : ℕ)
    (instruction : Instruction) (h : p[k]?=some instruction) (hBit : bit<2) :
    (compileFrom base scratch start p)[2*k+bit]?=(block base scratch (start+k) instruction)[bit]? := by
  induction p generalizing start k with
  | nil => simp at h
  | cons head p ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero] at h
      cases h
      simpa only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,compileFrom_cons] using
        block_append_head base scratch start bit instruction (compileFrom base scratch (start+1) p) hBit
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      rw [compileFrom_cons,show 2*(k+1)+bit=(2*k+bit)+2 by omega,block_append_skip]
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (start+1) k h

theorem compile_fetch (base scratch : ℕ) (p : Program) (k bit : ℕ)
    (instruction : Instruction) (h : p[k]?=some instruction) (hBit : bit<2) :
    (compile base scratch p)[2*k+bit]?=(block base scratch k instruction)[bit]? := by
  simpa only [compile,compileFrom,Nat.zero_add] using compileFrom_fetch base scratch 0 p k bit instruction h hBit

end NLAMemoryBaseCompiler
end
