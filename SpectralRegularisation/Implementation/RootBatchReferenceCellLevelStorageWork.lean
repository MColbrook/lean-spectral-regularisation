module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortCellRowsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceGridLogWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLANaturalIndexCode
def stageCellRows:List Assignment:=[.literal 190430 0,.literal 190431 1,.add 190421 180012 190430,
  .add 190422 181220 190430,.add 190423 183048 190430,.sub 114310 180000 185150,
  .add 180012 114310 190430,.add 114311 31 190430,.add 190346 31 190430,
  .literal 190432 3,.mul 190432 190432 114310,.add 114312 31 190432,.add 31 114312 190432]
def rowStageChanges:List ℕ:=stageCellRows.map destination

theorem stage_cell_rows (a:MachineState) (n d:ℕ) (dim:a.indices 180000=n) (cut:a.indices 185150=d):
    let b:=run stageCellRows a
    b.indices 180012=n-d ∧ b.indices 114310=n-d ∧ b.indices 114311=a.indices 31 ∧
      b.indices 190346=a.indices 31 ∧ b.indices 114312=a.indices 31+3*(n-d) ∧
      b.indices 31=a.indices 31+6*(n-d) ∧ b.indices 190421=a.indices 180012 ∧
      b.indices 190422=a.indices 181220 ∧ b.indices 190423=a.indices 183048 ∧
      b.memory=a.memory ∧ b.registers=a.registers ∧ ∀ k,k∉rowStageChanges → b.indices k=a.indices k:=by
  intro b
  have ix(k:ℕ)(good:k∉rowStageChanges):b.indices k=a.indices k:=by
    apply run_index_outside;intro s inside eq
    exact good (List.mem_map.mpr ⟨s,inside,eq.symm⟩)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _,ix⟩
  all_goals simp [b,stageCellRows,run,applyAssignment,destination,value,dim,cut] <;> omega

def describeHeap:List Assignment:=[.literal 190431 1,.add 190380 114310 190431,.literal 190381 2]
def reserveHeap:List Assignment:=[.literal 190430 0,.add 190425 190382 190430,.add 190365 190384 190430,
  .add 180012 190384 190430,.add 190362 31 190430,.add 31 31 190384,.add 31 31 190384]

theorem describe_heap (a:MachineState):
    let f:=run describeHeap a
    f.indices 190380=a.indices 114310+1 ∧ f.indices 190381=2 ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀ k,k∉[190380,190381,190431] → f.indices k=a.indices k:=by
  intro f
  refine ⟨?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [f,describeHeap,run,applyAssignment,destination,value]
  · simp [f,describeHeap,run,applyAssignment,destination,value]
  · intro k good;simp at good;simp [f,describeHeap,run,applyAssignment,destination,value,Function.update_apply,good]

theorem reserve_heap (a:MachineState) (H:ℕ) (k:a.indices 190382=H) (p:a.indices 190384=2^H):
    let f:=run reserveHeap a
    f.indices 190425=H ∧ f.indices 190365=2^H ∧ f.indices 180012=2^H ∧ f.indices 190362=a.indices 31 ∧
      f.indices 31=a.indices 31+2*2^H ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀ j,j∉[190430,190425,190365,180012,190362,31] → f.indices j=a.indices j:=by
  intro f
  refine ⟨?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals first | (intro j good;simp at good;simp [f,reserveHeap,run,applyAssignment,destination,value,Function.update_apply,good]) |
    (simp [f,reserveHeap,run,applyAssignment,destination,value,k,p] <;> omega)
end NLARootBatch.MomentGeometry
end
