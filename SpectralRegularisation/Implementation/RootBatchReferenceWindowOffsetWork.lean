module

public import SpectralRegularisation.Implementation.RootBatchReferencePaddedCellIndexWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCellValidityWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation
/-- The stencil is fixed at compile time. Both signed offsets are rational
machine literals, so scanning a 41×41 or 81×81 window needs no division. -/
def setOffset (K:ℕ) (o:Offset K):Program:=[
  .literal 190440 ((o.1.val:ℚ)-(K:ℚ)) 1,.add 190440 190495 190440 2,
  .literal 190441 ((o.2.val:ℚ)-(K:ℚ)) 3,.add 190441 190496 190441 4,.halt]
def offsetState (K:ℕ) (o:Offset K) (a:MachineState):MachineState:=
  let x:ℝ:=(o.1.val:ℝ)-(K:ℝ)
  let y:ℝ:=(o.2.val:ℝ)-(K:ℝ)
  let u:=Function.update (Function.update a.registers 190440 x) 190440 (a.registers 190495+x)
  {a with pc:=4,registers:=Function.update (Function.update u 190441 y) 190441 (a.registers 190496+y)}
theorem set_offset (K:ℕ) (o:Offset K) (I:GridKey) (a:MachineState) (pc:a.pc=0)
    (x:a.registers 190495=(I.1:ℝ)) (y:a.registers 190496=(I.2:ℝ)):
    ∃ f,execute (setOffset K o) 4 a=some f ∧ Halted (setOffset K o) f ∧
      f.registers 190440=((offsetCell K I o).1:ℝ) ∧ f.registers 190441=((offsetCell K I o).2:ℝ) ∧
      f.indices=a.indices ∧ f.memory=a.memory ∧ ∀ k,k≠190440 → k≠190441 → f.registers k=a.registers k:=by
  refine ⟨offsetState K o a,?_,rfl,?_,?_,rfl,rfl,?_⟩
  · simp [execute,step,setOffset,offsetState,pc,Function.update_apply]
  · simp [offsetState,offsetCell,x];ring
  · simp [offsetState,offsetCell,y];ring
  · intro k c d;simp [offsetState,Function.update_apply,c,d]
end NLARootBatch.MomentGeometry
end
