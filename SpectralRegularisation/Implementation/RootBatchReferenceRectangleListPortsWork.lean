module

public import SpectralRegularisation.Implementation.RootBatchReferenceAppendWindowLocatedWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def rowsAtFront:List Assignment:=[.literal 190519 0,.add 190480 31 190519]
def colsAtFront:List Assignment:=[.literal 190519 0,.add 190482 31 190519,.sub 190481 31 190480]
def finalWindowCounts:List Assignment:=[.literal 190519 0,.sub 190483 31 190482,.add 190521 190436 190519]
def windowBookFields:List ℕ:=[190480,190481,190482,190483,190519,190521]
theorem rows_at_front (a:MachineState):
    let b:=run rowsAtFront a
    b.indices 190480=a.indices 31 ∧ (∀ k,k∉[190519,190480] → b.indices k=a.indices k):=by
  intro b;constructor
  · simp [b,rowsAtFront,run,applyAssignment,destination,value]
  · intro k q;simp at q;simp [b,rowsAtFront,run,applyAssignment,destination,value,Function.update_apply,q]
theorem cols_at_front (a:MachineState):
    let b:=run colsAtFront a
    b.indices 190482=a.indices 31 ∧ b.indices 190481=a.indices 31-a.indices 190480 ∧
      (∀ k,k∉[190519,190482,190481] → b.indices k=a.indices k):=by
  intro b;refine ⟨?_,?_,?_⟩
  all_goals first | (intro k q;simp at q;simp [b,colsAtFront,run,applyAssignment,destination,value,Function.update_apply,q]) |
    simp [b,colsAtFront,run,applyAssignment,destination,value]
theorem final_window_counts (a:MachineState):
    let b:=run finalWindowCounts a
    b.indices 190483=a.indices 31-a.indices 190482 ∧ b.indices 190521=a.indices 190436 ∧
      (∀ k,k∉[190519,190483,190521] → b.indices k=a.indices k):=by
  intro b;refine ⟨?_,?_,?_⟩
  all_goals first | (intro k q;simp at q;simp [b,finalWindowCounts,run,applyAssignment,destination,value,Function.update_apply,q]) |
    simp [b,finalWindowCounts,run,applyAssignment,destination,value]
theorem WindowReady.copy {n h start:ℕ} {x:Fin n→ℂ} {I:GridKey} {a b:MachineState} (r:WindowReady x h start I a)
    (idx:∀ k,k∈[190490,190345,190492,190491,190425,190365] → b.indices k=a.indices k)
    (reals:b.registers=a.registers) (memory:b.memory=a.memory) (space:a.indices 31≤b.indices 31):WindowReady x h start I b:=by
  refine ⟨(idx _ (by decide)).trans r.dimension,(idx _ (by decide)).trans r.level,
    (idx _ (by decide)).trans r.stride,(idx _ (by decide)).trans r.startAddr,(idx _ (by decide)).trans r.depth,
    (idx _ (by decide)).trans r.leaves,(congrFun reals _).trans r.radix,(congrFun reals _).trans r.cx,
    (congrFun reals _).trans r.cy,r.room.trans space,?_⟩
  rw [memory];exact r.stored
end NLARootBatch.MomentGeometry
end
