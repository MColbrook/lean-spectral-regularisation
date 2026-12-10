module

public import SpectralRegularisation

@[expose] public section

/-! Compile-time renaming of natural-register operands in the fixed17-opcode
machine. Instruction addresses, rational literals, real-register names, stored
memory words and execution ticks are not changed by this transformation. -/
noncomputable section
set_option autoImplicit false
namespace NLARootNaturalRegisterCompiler
open DeterministicSpectralRegularisation

def writtenIndex : Instruction→Option ℕ
  | .indexLiteral d _ _ => some d
  | .indexAdd d _ _ _ => some d
  | .indexSub d _ _ _ => some d
  | .indexMul d _ _ _ => some d
  | _ => none

def naturalWrites (p : Program) : List ℕ := p.filterMap writtenIndex

def renameInstruction (σ : Equiv.Perm ℕ) : Instruction→Instruction
  | .literal d q j => .literal d q j
  | .copy d a j => .copy d a j
  | .add d a b j => .add d a b j
  | .sub d a b j => .sub d a b j
  | .mul d a b j => .mul d a b j
  | .div d a b j => .div d a b j
  | .branchLT a b j k => .branchLT a b j k
  | .branchEQ a b j k => .branchEQ a b j k
  | .read d a j => .read d (σ a) j
  | .write a v j => .write (σ a) v j
  | .indexLiteral d v j => .indexLiteral (σ d) v j
  | .indexAdd d a b j => .indexAdd (σ d) (σ a) (σ b) j
  | .indexSub d a b j => .indexSub (σ d) (σ a) (σ b) j
  | .indexMul d a b j => .indexMul (σ d) (σ a) (σ b) j
  | .indexBranchLT a b j k => .indexBranchLT (σ a) (σ b) j k
  | .indexToReal d a j => .indexToReal d (σ a) j
  | .halt => .halt

def renameProgram (σ : Equiv.Perm ℕ) (p : Program) : Program :=
  p.map (renameInstruction σ)

def renameState (σ : Equiv.Perm ℕ) (s : MachineState) : MachineState :=
  {s with indices:=fun i=>s.indices (σ.symm i)}

theorem writtenIndex_rename (σ : Equiv.Perm ℕ) (instruction : Instruction) :
    writtenIndex (renameInstruction σ instruction)=(writtenIndex instruction).map σ := by
  cases instruction <;> rfl

theorem renameInstruction_halt (σ : Equiv.Perm ℕ) :
    renameInstruction σ .halt=.halt := rfl

theorem renameProgram_length (σ : Equiv.Perm ℕ) (p : Program) :
    (renameProgram σ p).length=p.length := by simp [renameProgram]

theorem renameState_pc (σ : Equiv.Perm ℕ) (s : MachineState) :
    (renameState σ s).pc=s.pc := rfl

theorem renameState_registers (σ : Equiv.Perm ℕ) (s : MachineState) :
    (renameState σ s).registers=s.registers := rfl

theorem renameState_memory (σ : Equiv.Perm ℕ) (s : MachineState) :
    (renameState σ s).memory=s.memory := rfl

theorem renameState_indices (σ : Equiv.Perm ℕ) (s : MachineState) (i : ℕ) :
    (renameState σ s).indices i=s.indices (σ.symm i) := rfl

theorem renameState_inverse (σ : Equiv.Perm ℕ) (s : MachineState) :
    renameState σ.symm (renameState σ s)=s := by
  cases s
  simp [renameState]

theorem update_comp_symm {α : Type*} (σ : Equiv.Perm ℕ) (f : ℕ→α) (d : ℕ) (value : α) :
    (fun i=>(Function.update f d value) (σ.symm i))=
      Function.update (fun i=>f (σ.symm i)) (σ d) value := by
  funext i
  by_cases hi : i=σ d
  · subst i
    simp
  · have hn : σ.symm i≠d := by
      intro h
      apply hi
      calc
        i=σ (σ.symm i) := (σ.apply_symm_apply i).symm
        _=σ d := congrArg σ h
    simp [Function.update_of_ne hi,Function.update_of_ne hn]

theorem renameState_update_indices (σ : Equiv.Perm ℕ) (s : MachineState) (d value : ℕ) :
    renameState σ {s with indices:=Function.update s.indices d value}=
      {renameState σ s with indices:=Function.update (renameState σ s).indices (σ d) value} :=
  congrArg (fun f : ℕ→ℕ=>{s with indices:=f}) (update_comp_symm σ s.indices d value)

end NLARootNaturalRegisterCompiler
end
