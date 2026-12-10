module

public import SpectralRegularisation.Implementation.RootBatchReferenceActualDualScalesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
/-- Publish the fresh frontier immediately past the contiguous QR input.
The preceding gather writes exactly this vector and possibly a scratch
vector below it. All QR input pointers, scalar words and memory survive. -/
def closeColumn : Program := [.indexAdd 171245 178100 178100 1,.indexAdd 31 178120 171245 2,.halt]
def closed (s:MachineState) : MachineState :=
  let size:=2*s.indices 178100
  {s with pc:=2,indices:=Function.update (Function.update s.indices 171245 size) 31 (s.indices 178120+size)}
theorem close_column (s : MachineState) (pc:s.pc=0) :
    execute closeColumn 2 s=some (closed s) ∧ Halted closeColumn (closed s) ∧
    (closed s).indices 31=(closed s).indices 178120+2*(closed s).indices 178100 ∧
    (∀ i, i≠31 → i≠171245 → (closed s).indices i=s.indices i) ∧
    (closed s).memory=s.memory ∧ (closed s).registers=s.registers := by
  refine ⟨?_,rfl,?_,?_,rfl,rfl⟩
  · simp [execute,step,closeColumn,closed,pc,two_mul]
  · simp [closed]
  · intro i a b; simp [closed,Function.update_apply,a,b]
theorem append_public_front (P : Program) {s f : MachineState} {t : ℕ}
    (executed:execute P t s=some f) (halt:Halted P f) :
    ∃ g, execute (sequenceProgram P closeColumn) (t+3) s=some g ∧
      Halted (sequenceProgram P closeColumn) g ∧ g.indices 31=g.indices 178120+2*g.indices 178100 ∧
      (∀ i, i≠31 → i≠171245 → g.indices i=f.indices i) ∧ g.memory=f.memory ∧ g.registers=f.registers := by
  obtain ⟨e,h,front,ix,mem,regs⟩:=close_column {f with pc:=0} rfl
  exact ⟨_,execute_sequence _ _ _ _ _ _ _ executed halt e,halted_sequence _ _ _ h,front,ix,mem,regs⟩
end NLARootBatch.ReferenceTransport
end
