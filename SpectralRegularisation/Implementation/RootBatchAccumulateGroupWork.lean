module

public import SpectralRegularisation.Implementation.RootBatchAddGroupRowWork
public import SpectralRegularisation.Implementation.RootBatchActualGroupSweepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode NLARootBatch.Gather NLANodewiseQuotient

def sumGroupScan := code 132752 132701 132758 addGroupRow
def sumSlot (a : MachineState) (j : ℕ) := a.indices 132797+2*j
def termSlot (a : MachineState) (j : ℕ) := a.indices 132790+2*j
def accumulated (a : MachineState) (j : ℕ) := complexWord a.memory (sumSlot a j)+complexWord a.memory (termSlot a j)

structure SumProgress (a : MachineState) (j : ℕ) (s : MachineState) : Prop where
  ix : ∀ q : ℕ,132700≤q → q≠132752 → s.indices q=a.indices q
  values : ∀ i<j,complexWord s.memory (sumSlot a i)=accumulated a i
  outside : ∀ x,x<a.indices 132797 ∨ a.indices 132797+2*j≤x → s.memory x=a.memory x

theorem next_sum_group_row {a s : MachineState} {rows j : ℕ} (cur : SumProgress a j s) (lt : j<rows)
    (idx : s.indices 132752=j) (separate : a.indices 132797+2*rows≤a.indices 132790) :
    ∃ f,execute addGroupRow 15 {s with pc:=0}=some f ∧ Halted addGroupRow f ∧
      SumProgress a (j+1) (countedLoopBump (relocateState 1 f) 132752 132758 0) := by
  let c:={s with pc:=0}
  obtain ⟨f,ex,done,val,frame⟩:=add_group_row c rfl
  have addr : sumCoordinate c=sumSlot a j:=by simp [sumCoordinate,sumSlot,c,idx,cur.ix 132797 (by decide) (by decide)]
  have term : termCoordinate c=termSlot a j:=by simp [termCoordinate,termSlot,c,idx,cur.ix 132790 (by decide) (by decide)]
  rw [addr,term] at val;rw [addr] at frame
  have first : complexWord c.memory (sumSlot a j)=complexWord a.memory (sumSlot a j):=by
    apply Complex.ext <;> apply cur.outside <;> right <;> unfold sumSlot <;> omega
  have second : complexWord c.memory (termSlot a j)=complexWord a.memory (termSlot a j):=by
    apply Complex.ext <;> apply cur.outside <;> right <;> unfold termSlot <;> omega
  rw [first,second] at val
  refine ⟨f,ex,done,?_,?_,?_⟩
  · intro q hi ne;simpa [countedLoopBump,relocateState,Function.update_of_ne ne] using (add_group_indices ex q hi).trans (cur.ix q hi ne)
  · intro i hi;by_cases eq : i=j
    · subst i;exact val
    · have prev : complexWord f.memory (sumSlot a i)=complexWord s.memory (sumSlot a i):=by
        apply Complex.ext <;> apply frame <;> unfold sumSlot <;> omega
      exact prev.trans (cur.values i (by omega))
  · intro x hx
    exact (frame x (by unfold sumSlot;omega) (by unfold sumSlot;omega)).trans (cur.outside x (by omega))

/-- Add the first d_b coordinates in place. The sum's remaining coordinates,
other group contributions, and all source tables are protected. -/
theorem add_group_block (a : MachineState) (pc : a.pc=0) (rows : ℕ) (dim : a.indices 132701=rows)
    (start : a.indices 132752=0) (one : a.indices 132758=1)
    (separate : a.indices 132797+2*rows≤a.indices 132790) :
    ∃ t f,execute sumGroupScan t a=some f ∧ Halted sumGroupScan f ∧ t≤17*rows+1 ∧
      (∀ i<rows,complexWord f.memory (sumSlot a i)=accumulated a i) ∧
      (∀ x,x<a.indices 132797 ∨ a.indices 132797+2*rows≤x → f.memory x=a.memory x) := by
  have init : SumProgress a 0 a:=⟨fun _ _ _=>rfl,fun _ h=>False.elim (by omega),fun _ _=>rfl⟩
  have body (j : ℕ) (s : MachineState) (lt : j<rows) (_ : s.pc=0) (idx : s.indices 132752=j)
      (dim : s.indices 132701=rows) (one : s.indices 132758=1) (cur : SumProgress a j s) :
      ∃ t b,execute sumGroupScan t {s with pc:=1}=some b ∧ 17*j+t+2≤17*(j+1) ∧
        sumGroupScan[b.pc]?=some (.indexAdd 132752 132752 132758 0) ∧ b.indices 132752=j ∧ b.indices 132701=rows ∧
        b.indices 132758=1 ∧ SumProgress a (j+1) (countedLoopBump b 132752 132758 0) := by
    obtain ⟨f,ex,h,next⟩:=next_sum_group_row cur lt idx separate
    obtain ⟨go,stop⟩:=kernel_execute 132752 132701 132758 addGroupRow {s with pc:=1} f rfl 15 ex h
    have ix:=add_group_indices ex
    exact ⟨_,_,go,by omega,stop,(ix _ (by decide)).trans idx,(ix _ (by decide)).trans dim,(ix _ (by decide)).trans one,next⟩
  obtain ⟨t,f,go,exit,_,_,_,pr,time⟩:=counted_by_cost sumGroupScan 132752 132701 132758 0 1 (addGroupRow.length+1) rows
    (fun j=>17*j) (by decide) (by decide) (guard_at ..) (SumProgress a) body rows 0 a (by omega) pc start dim one init
  exact ⟨t,f,go,code_halted _ _ _ _ _ exit,by omega,pr.values,pr.outside⟩
end NLARootBatch.Packed
end
