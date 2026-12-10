module

public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalTaylorRatiosWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation

def centerFromCellKeys:Program:=[
  .literal 190442 8 1,.div 190414 190442 190368 2,.literal 190442 (1/2) 3,.add 190412 190440 190442 4,
  .add 190413 190441 190442 5,.mul 190412 190412 190414 6,.mul 190413 190413 190414 7,.literal 190442 4 8,
  .sub 190412 190412 190442 9,.sub 190413 190413 190442 10,.halt]
def actualCenterState (s:MachineState):MachineState:=
  let w:=8/s.registers 190368
  let x:=s.registers 190440+1/2
  let y:=s.registers 190441+1/2
  let r0:=Function.update (Function.update (Function.update s.registers 190442 8) 190414 w) 190442 (1/2)
  let r1:=Function.update (Function.update r0 190412 x) 190413 y
  let r2:=Function.update (Function.update (Function.update r1 190412 (x*w)) 190413 (y*w)) 190442 4
  {s with pc:=10,registers:=Function.update (Function.update r2 190412 (x*w-4)) 190413 (y*w-4)}
theorem center_from_cell_keys (s:MachineState) (pc:s.pc=0) (I:GridKey) (h:ℕ)
    (radix:s.registers 190368=(2:ℝ)^h) (x:s.registers 190440=(I.1:ℝ)) (y:s.registers 190441=(I.2:ℝ)):
    ∃ f,execute centerFromCellKeys 10 s=some f ∧ Halted centerFromCellKeys f ∧
      cellCenterAt f=cellCenter (cellWidth h) I ∧ f.registers 190414=cellWidth h ∧ f.memory=s.memory ∧
      f.indices=s.indices ∧ ∀ k,k∉[190412,190413,190414,190442] → f.registers k=s.registers k:=by
  refine ⟨actualCenterState s,?_,rfl,?_,?_,rfl,rfl,?_⟩
  · have nz:s.registers 190368≠0:=by rw [radix];positivity
    norm_num [execute,step,centerFromCellKeys,actualCenterState,pc,Function.update_apply,nz]
  · apply Complex.ext <;> simp [actualCenterState,cellCenterAt,cellCenter,axisCenter,cellWidth,radix,x,y] <;> ring
  · simp [actualCenterState,cellWidth,radix]
  · intro k good;simp at good;simp [actualCenterState,Function.update_apply,good]
end NLARootBatch.MomentGeometry
end
