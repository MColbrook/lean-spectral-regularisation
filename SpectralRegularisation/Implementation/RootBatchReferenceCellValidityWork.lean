module

public import SpectralRegularisation.Implementation.RootBatchReferencePaddedCellKeysWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation

/-- Neighbor offsets may fall outside the finite grid, even with a target
on its boundary. The physical test prevents aliasing a valid scalar code. -/
def cellValidity:Program:=[.literal 190493 0 1,.branchLT 190440 190493 7 2,.branchLT 190440 190368 3 7,
  .branchLT 190441 190493 7 4,.branchLT 190441 190368 5 7,.indexLiteral 190493 1 6,
  .indexLiteral 190494 0 8,.indexLiteral 190493 0 8,.halt]
def finishedCellValidity (a:MachineState) (valid:Bool):MachineState:=
  let ii:=Function.update a.indices 190493 (if valid then 1 else 0)
  {a with pc:=8,registers:=Function.update a.registers 190493 0,indices:=if valid then Function.update ii 190494 0 else ii}

theorem cell_validity (a:MachineState) (pc:a.pc=0) (I:GridKey) (h:ℕ)
    (rad:a.registers 190368=(2:ℝ)^h) (x:a.registers 190440=(I.1:ℝ)) (y:a.registers 190441=(I.2:ℝ)):
    ∃ t f,execute cellValidity t a=some f ∧ Halted cellValidity f ∧ t≤7 ∧
      (f.indices 190493=1 ↔ inGrid h I) ∧ (f.indices 190493=0 ∨ f.indices 190493=1) ∧ f.memory=a.memory ∧
      (∀ j,j≠190493 → j≠190494 → f.indices j=a.indices j) ∧ ∀ j,j≠190493 → f.registers j=a.registers j:=by
  have grid:inGrid h I ↔ 0≤a.registers 190440 ∧ a.registers 190440<a.registers 190368 ∧
      0≤a.registers 190441 ∧ a.registers 190441<a.registers 190368:=by
    rw [x,y,rad];unfold inGrid;push_cast;norm_cast
  by_cases x0:a.registers 190440<0
  · refine ⟨3,finishedCellValidity a false,?_,rfl,by decide,?_,by simp [finishedCellValidity],rfl,?_,?_⟩
    · simp [execute,step,cellValidity,finishedCellValidity,pc,x0,Function.update_apply]
    · simp [finishedCellValidity,grid,not_le.mpr x0]
    · intro j p q;simp [finishedCellValidity,Function.update_apply,p]
    · intro j p;simp [finishedCellValidity,Function.update_apply,p]
  by_cases x1:a.registers 190440<a.registers 190368
  · by_cases y0:a.registers 190441<0
    · refine ⟨5,finishedCellValidity a false,?_,rfl,by decide,?_,by simp [finishedCellValidity],rfl,?_,?_⟩
      · simp [execute,step,cellValidity,finishedCellValidity,pc,x0,x1,y0,Function.update_apply]
      · simp [finishedCellValidity,grid,not_le.mpr y0]
      · intro j p q;simp [finishedCellValidity,Function.update_apply,p]
      · intro j p;simp [finishedCellValidity,Function.update_apply,p]
    by_cases y1:a.registers 190441<a.registers 190368
    · refine ⟨7,finishedCellValidity a true,?_,rfl,le_rfl,?_,by simp [finishedCellValidity],rfl,?_,?_⟩
      · simp [execute,step,cellValidity,finishedCellValidity,pc,x0,x1,y0,y1,Function.update_apply]
      · simp [finishedCellValidity,grid,le_of_not_gt x0,le_of_not_gt y0,x1,y1]
      · intro j p q;simp [finishedCellValidity,Function.update_apply,p,q]
      · intro j p;simp [finishedCellValidity,Function.update_apply,p]
    · refine ⟨6,finishedCellValidity a false,?_,rfl,by decide,?_,by simp [finishedCellValidity],rfl,?_,?_⟩
      · simp [execute,step,cellValidity,finishedCellValidity,pc,x0,x1,y0,y1,Function.update_apply]
      · simp [finishedCellValidity,grid,y1]
      · intro j p q;simp [finishedCellValidity,Function.update_apply,p]
      · intro j p;simp [finishedCellValidity,Function.update_apply,p]
  · refine ⟨4,finishedCellValidity a false,?_,rfl,by decide,?_,by simp [finishedCellValidity],rfl,?_,?_⟩
    · simp [execute,step,cellValidity,finishedCellValidity,pc,x0,x1,Function.update_apply]
    · simp [finishedCellValidity,grid,x1]
    · intro j p q;simp [finishedCellValidity,Function.update_apply,p]
    · intro j p;simp [finishedCellValidity,Function.update_apply,p]
end NLARootBatch.MomentGeometry
end
