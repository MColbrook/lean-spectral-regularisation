module

public import SpectralRegularisation.Implementation.RootBatchOriginalAfterTransformWork
public import SpectralRegularisation.Implementation.RootBatchSelectedLeftAdjointWork
public import SpectralRegularisation.Implementation.RootBatchQRSelectedScaleBothNormsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def orientTarget (side:Bool):Program:=if side then conjugateLeftRecord else [.halt]
def orientedCompact (side:Bool) (x:ℂ):ℂ:=if side then star x else x
theorem orient_target_row (side:Bool) (a:MachineState) (pc:a.pc=0)
    (span:compactRowBase a side+2*a.indices 143000≤a.indices 31):
    ∃ t f,execute (orientTarget side) t a=some f ∧ Halted (orientTarget side) f ∧ t≤49*a.indices 143000+47 ∧
      (∀ j<a.indices 143000,compactValue f side j=orientedCompact side (compactValue a side j)) ∧
      (∀ x,x<a.indices 31 → (x<compactRowBase a side ∨ compactRowBase a side+2*a.indices 143000≤x) → f.memory x=a.memory x) ∧
      f.indices 31=a.indices 31 ∧ f.indices 143010=a.indices 143010 ∧ f.indices 143000=a.indices 143000 ∧
      f.indices (selectedPanel side)=a.indices (selectedPanel side) ∧ f.indices 125=a.indices 125 ∧
      f.indices 140=a.indices 140 ∧ f.indices 132699=a.indices 132699:=by
  cases side
  · refine ⟨0,a,rfl,?_,by omega,fun _ _=>rfl,fun _ _ _=>rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp [Halted,orientTarget,pc]
  · obtain ⟨t,f,ex,hh,bill,rows,old,top,ord,width,src⟩:=conjugate_selected_left_row a pc span
    have base:compactRowBase f true=compactRowBase a true:=by unfold compactRowBase;simp only [selectedPanel,ite_true] at *; rw [src,ord,width]
    have ix (k:ℕ) (hk:k∈[125,140,132699]):f.indices k=a.indices k:=by
      apply execute_keeps_index _ _ _ _ _ _ ex;simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with h|h|h <;> subst k <;> unfold programKeepsIndex <;> decide +kernel
    exact ⟨t,f,ex,hh,bill,fun j hj=>by unfold compactValue;rw [base];exact rows j hj,old,top,ord,width,src,
      ix _ (by decide),ix _ (by decide),ix _ (by decide)⟩
end NLARootBatch.Packed
end
