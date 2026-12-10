module


public import SpectralRegularisation.Implementation.RootAssemblyPrivateRunWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridSelect
open DeterministicSpectralRegularisation

def candidate (col : Bool) : ℕ := if col then 9 else 8

def initCode : Program :=
  [.indexLiteral 10 0 1,.indexAdd 15 16 10 2,.literal 0 0 3,.halt]

def initState (s : MachineState) : MachineState where
  pc:=3
  registers:=Function.update s.registers 0 0
  indices:=Function.update (Function.update s.indices 10 0) 15 (s.indices 16)
  memory:=s.memory

theorem init_run (s : MachineState) :
    execute initCode 3 {s with pc:=0}=some (initState s) ∧ Halted initCode (initState s) := by
  constructor
  · simp [execute,step,initCode,initState]
  · rfl

def pickCode (col : Bool) : Program :=
  [.branchLT 0 12 1 2,.copy 13 (candidate col) 2,
   .add (candidate col) (candidate col) 14 3,.indexAdd 20 20 14 4,.halt]

def pickState (col : Bool) (s : MachineState) : MachineState where
  pc:=4
  registers:=Function.update
    (if s.registers 0<s.registers 12 then Function.update s.registers 13 (s.registers (candidate col))
     else s.registers) (candidate col) (s.registers (candidate col)+s.registers 14)
  indices:=Function.update s.indices 20 (s.indices 20+s.indices 14)
  memory:=s.memory

theorem pick_run (col : Bool) (s : MachineState) :
    ∃ t,execute (pickCode col) t {s with pc:=0}=some (pickState col s) ∧
      Halted (pickCode col) (pickState col s) ∧ t≤4 := by
  by_cases h : s.registers 0<s.registers 12
  · refine ⟨4,?_,?_,by decide⟩
    · cases col <;> simp [execute,step,pickCode,pickState,candidate,h]
    · cases col <;> rfl
  · refine ⟨3,?_,?_,by decide⟩
    · cases col <;> simp [execute,step,pickCode,pickState,candidate,h]
    · cases col <;> rfl

theorem pick_values (col : Bool) (s : MachineState) :
    let f:=pickState col s
    (f.registers 13=if s.registers 0<s.registers 12 then s.registers (candidate col) else s.registers 13) ∧
    f.registers (candidate col)=s.registers (candidate col)+s.registers 14 ∧
    (∀ j,j≠13 → j≠candidate col → f.registers j=s.registers j) ∧
    f.indices 20=s.indices 20+s.indices 14 ∧ (∀ j,j≠20 → f.indices j=s.indices j) ∧ f.memory=s.memory := by
  intro f
  cases col <;> by_cases b : s.registers 0<s.registers 12 <;>
    simp [f,pickState,candidate,b] <;> constructor
  all_goals intros <;> simp_all

end NLARootAssemblyGridSelect
end
