module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantDomainDraftWork
public import SpectralRegularisation.Implementation.ExactPivotDeterminantCopyDraftWork

@[expose] public section

/-! Actual setup and empty-matrix branch. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation

def countReady (s : MachineState) : MachineState :=
  { s with
    pc := 8
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update s.indices
      42600 0) 42601 1) 42602 2) 42603 (s.indices 0)) 42604 (s.indices 15))
      42605 (s.indices 17)) 42606 (s.indices 0*s.indices 0)) 42607 (s.indices 0*s.indices 0*2) }

def pointersReady (s : MachineState) : MachineState :=
  { countReady s with
    pc := 11
    indices := Function.update (Function.update (Function.update (countReady s).indices
      42610 0) 42611 (s.indices 15)) 42612 (s.indices 17) }

def copyReady (s : MachineState) : MachineState :=
  { pointersReady s with
    pc := 15
    registers := Function.update (Function.update (Function.update
      (Function.update s.registers 0 0) 1 1) 2 1) 3 0 }

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute determinantProgram 15 s=some (copyReady s) := by
  have hc : execute determinantProgram 8 s=some (countReady s) := by
    simp [execute,step,determinantProgram,hp,countReady]
  have ha : execute determinantProgram 3 (countReady s)=some (pointersReady s) := by
    simp [execute,step,determinantProgram,countReady,pointersReady]
  have hr : execute determinantProgram 4 (pointersReady s)=some (copyReady s) := by
    simp [execute,step,determinantProgram,pointersReady,copyReady,countReady]
  rw [show 15=8+(3+4) from rfl,execute_add,hc,Option.bind_some,
    execute_add,ha,Option.bind_some]
  exact hr

theorem copyReady_invariant (s : MachineState) (k source arena : ℕ)
    (hK : s.indices 0=k) (hS : s.indices 15=source) (hA : s.indices 17=arena) :
    CopyInvariant s.memory (2*k*k) source arena 0 (copyReady s) := by
  constructor
  · simp [copyReady,pointersReady,countReady,hK,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  · simp [copyReady,pointersReady,countReady]
  · simp [copyReady,pointersReady,countReady]
  · simp [copyReady,pointersReady,countReady,hS]
  · simp [copyReady,pointersReady,countReady,hA]
  · simp [copyReady,pointersReady,countReady,memoryBlockWrite_zero]

theorem copied_matrix (s : MachineState) (k source arena : ℕ)
    (hp : s.pc=0) (hK : s.indices 0=k) (hS : s.indices 15=source)
    (hA : s.indices 17=arena) (hSeparate : source+2*k*k ≤ arena) :
    ∃ final,execute determinantProgram (15+(7*(2*k*k)+1)) s=some final ∧ final.pc=22 ∧
      final.memory=memoryBlockWrite s.memory arena (2*k*k) (fun q=>s.memory (source+q)) := by
  obtain ⟨final,he,hf,hm⟩:=copy_loop s.memory (2*k*k) source arena hSeparate
    (copyReady s) rfl (copyReady_invariant s k source arena hK hS hA)
  refine ⟨final,?_,hf,hm⟩
  rw [execute_add,setup_execute s hp,Option.bind_some]
  exact he

def regularReturn (s : MachineState) : MachineState :=
  { s with
    pc := 136
    indices := Function.update (Function.update (Function.update s.indices
      0 (s.indices 42603+s.indices 42600)) 16 (s.indices 42605+s.indices 42600))
      17 (s.indices 42605+s.indices 42607)
    registers := Function.update (Function.update s.registers 8 (s.registers 2)) 9 (s.registers 3) }

theorem regularReturn_execute (s : MachineState) (hp : s.pc=131) :
    execute determinantProgram 5 s=some (regularReturn s) := by
  simp [execute,step,determinantProgram,hp,regularReturn]

def emptyReady (s : MachineState) : MachineState :=
  { copyReady s with pc:=131,indices:=Function.update (copyReady s).indices 42620 0 }

def emptyResult (s : MachineState) : MachineState := regularReturn (emptyReady s)

theorem empty_tail_execute (s : MachineState) (hK : s.indices 0=0) :
    execute determinantProgram 8 (copyReady s)=some (emptyResult s) := by
  have he : execute determinantProgram 3 (copyReady s)=some (emptyReady s) := by
    simp [execute,step,determinantProgram,copyReady,pointersReady,countReady,emptyReady,hK]
  rw [show 8=3+5 from rfl,execute_add,he,Option.bind_some]
  exact regularReturn_execute (emptyReady s) rfl

theorem empty_matrix_correct (s : MachineState) (hp : s.pc=0) (hK : s.indices 0=0) :
    execute determinantProgram 23 s=some (emptyResult s) ∧ Halted determinantProgram (emptyResult s) ∧
      DivisionsDefined determinantProgram s 23 ∧
      (⟨(emptyResult s).registers 8,(emptyResult s).registers 9⟩:ℂ)=1 ∧
      (emptyResult s).indices 0=0 ∧ (emptyResult s).indices 16=s.indices 17 ∧
      (emptyResult s).indices 17=s.indices 17 ∧ (emptyResult s).memory=s.memory ∧
      (∀ i : ℕ,42700 ≤ i → (emptyResult s).indices i=s.indices i) ∧
      (∀ i : ℕ,32 ≤ i → (emptyResult s).registers i=s.registers i) := by
  have he : execute determinantProgram 23 s=some (emptyResult s) := by
    rw [show 23=15+8 from rfl,execute_add,setup_execute s hp,Option.bind_some]
    exact empty_tail_execute s hK
  refine ⟨he,rfl,successful_execution_divisions_defined determinantProgram s (emptyResult s) 23 he,
    ?_,?_,?_,?_,rfl,?_,?_⟩
  · apply Complex.ext <;> simp [emptyResult,regularReturn,emptyReady,copyReady,pointersReady,countReady,hK]
  · simp [emptyResult,regularReturn,emptyReady,copyReady,pointersReady,countReady,hK]
  · simp [emptyResult,regularReturn,emptyReady,copyReady,pointersReady,countReady,hK]
  · simp [emptyResult,regularReturn,emptyReady,copyReady,pointersReady,countReady,hK]
  · exact (determinant_high_frames s (emptyResult s) 23 he).1
  · exact (determinant_high_frames s (emptyResult s) 23 he).2

end NLAExactPivotDeterminantDraft
