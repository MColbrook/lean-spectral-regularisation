module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellSliceMeaningWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAFastL1RecordMemory NLAFastL1Record
def sortedRankCell {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (i:Fin n):GridKey:=sourceKey (cellWidth h) (x (spatialPermutation x h i))
def rankEarlier {n:ℕ} (i:Fin n):Fin n:=⟨i.val-1,by have:=i.isLt;omega⟩
def FirstCellRank {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (i:Fin n):Prop:=
  i.val=0 ∨ sortedRankCell x h (rankEarlier i)≠sortedRankCell x h i

theorem read_sorted_cell_xy {n:ℕ} (x:Fin n→ℂ) (h ptr:ℕ) (mem:ℕ→ℝ)
    (rows:ReadsRows mem ptr (sortedCells x h)) (i:Fin n):
    mem (ptr+3*i.val)=((sortedRankCell x h i).1:ℝ) ∧ mem (ptr+3*i.val+1)=((sortedRankCell x h i).2:ℝ):=by
  have room:i.val<(sortedCells x h).length:=by simpa [sorted_cells_length] using i.isLt
  have w:=NLARootBatch.PrecisionGroups.read_stored_row mem ptr (sortedCells x h) i.val room rows
  have sorted:gridRow x h (spatialPermutation x h i)=sortedGridRow x h i:=cell_ordinal_row x h i
  change readRecord mem ptr i.val=sortedGridRow x h i at w
  rw [←sorted] at w
  exact ⟨congrArg key w,congrArg label w⟩

def rankCellAddresses:List Assignment:=[.literal 190501 0,.literal 190502 1,.literal 190503 3,
  .sub 190504 190521 190502,.mul 190504 190504 190503,.add 190504 114352 190504,.add 190505 190504 190502,
  .mul 190506 190521 190503,.add 190506 114352 190506,.add 190507 190506 190502]
theorem rank_cell_addresses (a:MachineState):
    let e:=run rankCellAddresses a
    let j:=a.indices 190521
    let p:=a.indices 114352
    e.indices 190501=0 ∧ e.indices 190504=p+3*(j-1) ∧ e.indices 190505=p+3*(j-1)+1 ∧
      e.indices 190506=p+3*j ∧ e.indices 190507=p+3*j+1 ∧ e.memory=a.memory ∧ e.registers=a.registers ∧
      ∀ k,k∉[190501,190502,190503,190504,190505,190506,190507] → e.indices k=a.indices k:=by
  intro e j p;refine ⟨?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals first | (intro k keep;simp at keep;simp [e,rankCellAddresses,run,applyAssignment,value,destination,Function.update_apply,keep]) |
    simp [e,j,p,rankCellAddresses,run,applyAssignment,value,destination,Nat.mul_comm]
end NLARootBatch.MomentGeometry
end
