module

public import SpectralRegularisation.Implementation.RootBatchGroupScanStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode NLARootBatch.Gather NLANodewiseQuotient

/-- Execute every occupied group for one selected target. The physical
counter orders the 21-word records. The accumulated words contain the
sum of their decoded original-coordinate contributions to the stated
absolute error. The cost sums the actual (varying) rank, bit and address
bounds across the groups. -/
theorem all_target_groups (a : MachineState) (pc : a.pc=0) (N count : ℕ) (left : Bool)
    (groups : ℕ→SelectedGroup) (q : ℕ→ℕ→ℕ) (values : ℕ→ℕ→ℂ)
    (book : StoredTargetGroups a N count left groups q values)
    (start : a.indices 133000=0) (dim : a.indices 133002=count) (one : a.indices 133003=1) :
    ∃ t f,execute (targetGroupScan left) t a=some f ∧ Halted (targetGroupScan left) f ∧
      t≤groupClockPrefix groups q (a.indices 143000) count+1 ∧
      (∀ i<N,‖complexWord f.memory (a.indices 132797+2*i)-
        (complexWord a.memory (a.indices 132797+2*i)+blockPrefix values count i)‖
        ≤(count:ℝ)*(1/(100000*(N:ℝ)^10))) ∧ GroupLoopFrame a f N ∧ f.indices 133000=count :=by
  have init : GroupLoopProgress a N values 0 a:=by
    refine ⟨⟨fun _ _ _ _=>rfl,rfl,rfl,fun _=>rfl,fun _ _ _=>rfl⟩,?_⟩
    intro i _;simp [blockPrefix]
  have body (j : ℕ) (s : MachineState) (lt : j<count) (_ : s.pc=0) (ix : s.indices 133000=j)
      (dc : s.indices 133002=count) (ic : s.indices 133003=1) (cur : GroupLoopProgress a N values j s) :=
    next_target_group book lt ix dc ic cur
  obtain ⟨t,f,run,exit,index,_,_,prog,time⟩:=counted_by_cost (targetGroupScan left) 133000 133002 133003
    0 1 ((scheduledContribution left).length+1) count (groupClockPrefix groups q (a.indices 143000))
    (by decide) (by decide) (guard_at ..) (GroupLoopProgress a N values) body count 0 a (by omega) pc start dim one init
  exact ⟨t,f,run,code_halted _ _ _ _ _ exit,by simpa [groupClockPrefix] using time,prog.error,⟨prog.frame.large,prog.frame.sum,prog.frame.node,prog.frame.panel,prog.frame.words⟩,index⟩
end NLARootBatch.Packed
end
