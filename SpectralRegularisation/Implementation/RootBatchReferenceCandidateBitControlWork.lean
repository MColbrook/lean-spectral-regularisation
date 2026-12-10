module

public import SpectralRegularisation.Implementation.RootBatchReferenceReadCandidateWork
public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalCellCenterWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def candidateBitControl:Program:=[.indexLiteral 191408 0 1,.literal 191408 1 2,.branchEQ 191407 191408 3 4,
  .indexLiteral 191409 1 5,.indexLiteral 191409 0 5,.halt]
def bitControlResult (a:MachineState) (b:ℕ):MachineState:=
  let ix:=Function.update (Function.update a.indices 191408 0) 191409 b
  {a with pc:=5,indices:=ix,registers:=Function.update a.registers 191408 1}
theorem candidate_bit_control (bit:ℕ) (a:MachineState) (pc:a.pc=0) (val:a.registers 191407=(bit:ℝ)) (bin:bit=0 ∨ bit=1):
    ∃ f,execute candidateBitControl 4 a=some f ∧ Halted candidateBitControl f ∧
      f.indices 191408=0 ∧ f.indices 191409=bit ∧ f.memory=a.memory ∧
      (∀ j,j≠191408 → j≠191409 → f.indices j=a.indices j) ∧ ∀ j,j≠191408 → f.registers j=a.registers j:=by
  refine ⟨bitControlResult a bit,?_,rfl,?_,?_,rfl,?_,?_⟩
  · rcases bin with rfl|rfl <;> simp [candidateBitControl,bitControlResult,pc,step,execute,val]
  · simp [bitControlResult]
  · simp [bitControlResult]
  · intro j lo hi;simp [bitControlResult,Function.update_apply,lo,hi]
  · intro j ne;simp [bitControlResult,Function.update_apply,ne]

theorem accepted_cell_far {n T h:ℕ} (x:Fin n→ℂ) (z:ℂ) (I:GridKey) (active:I∈acceptedKeys x z T h):
    8*cellWidth h<‖z-cellCenter (cellWidth h) I‖:=by
  obtain ⟨i,inside,eq⟩:=Finset.mem_image.mp active
  have selected:= (Finset.mem_filter.mp inside).2
  have far:= (first_far_some selected).2.1
  change 8*cellWidth h<‖z-cellCenter (cellWidth h) (sourceKey (cellWidth h) (x i))‖ at far
  rwa [eq] at far
end NLARootBatch.MomentGeometry
end
