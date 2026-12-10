module

public import SpectralRegularisation.Implementation.RootBatchScheduledContributionWork
public import SpectralRegularisation.Implementation.RootBatchBlockPrefixErrorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode NLARootBatch.Gather NLANodewiseQuotient

def targetGroupScan (left : Bool) :=code 133000 133002 133003 (scheduledContribution left)

structure GroupLoopFrame (a s : MachineState) (N : ℕ) : Prop where
  large : ∀ q,133000≤q → q≠133000 → q≠133005 → s.indices q=a.indices q
  sum : s.indices 132797=a.indices 132797
  node : s.indices 132750=a.indices 132750
  panel : ∀ left,s.indices (selectedPanel left)=a.indices (selectedPanel left)
  words : ∀ x,x<a.indices 133011 → (x<a.indices 132797 ∨ a.indices 132797+2*N≤x) → s.memory x=a.memory x

structure GroupLoopProgress (a : MachineState) (N : ℕ) (values : ℕ→ℕ→ℂ) (j : ℕ) (s : MachineState) : Prop where
  frame : GroupLoopFrame a s N
  error : ∀ i<N,‖complexWord s.memory (a.indices 132797+2*i)-(complexWord a.memory (a.indices 132797+2*i)+blockPrefix values j i)‖
    ≤(j:ℝ)*(1/(100000*(N:ℝ)^10))

/-- The read-only assumptions only mention visible input words and the
accumulator address. They can be supplied independently of any execution. -/
structure StoredTargetGroups (a : MachineState) (N count : ℕ) (left : Bool) (groups : ℕ→SelectedGroup)
    (q : ℕ→ℕ→ℕ) (values : ℕ→ℕ→ℂ) : Prop where
  room : a.indices 132797+2*N≤a.indices 133011
  height : ∀ j<count,(groups j).height≤N
  natural : ∀ s j,j<count → s.indices 133000=j → GroupLoopFrame a s N →
    ∀ x∈groupNaturalFields,s.memory (s.indices 133001+21*j+x.1)=(q j x.1:ℝ)
  data : ∀ s j,j<count → s.indices 133000=j → GroupLoopFrame a s N →
    (groups j).Inputs (directoryView (selectedGroupState s) (q j)) N left
  value : ∀ s j,j<count → s.indices 133000=j → GroupLoopFrame a s N →
    ∀ i<(groups j).height,(groups j).value (directoryView (selectedGroupState s) (q j)) left i=values j i
  zero : ∀ j<count,∀ i,(groups j).height≤ i → values j i=0

def groupTick (G : SelectedGroup) (q : ℕ→ℕ) (r : ℕ) :=
  (groupNaturalFields.map (fieldClock q)).sum+43+G.clock r

def groupClockPrefix (groups : ℕ→SelectedGroup) (q : ℕ→ℕ→ℕ) (r j : ℕ) :=
  ∑ i∈Finset.range j,groupTick (groups i) (q i) r

theorem next_target_group {a s : MachineState} {N count j : ℕ} {left : Bool} {groups : ℕ→SelectedGroup}
    {q : ℕ→ℕ→ℕ} {values : ℕ→ℕ→ℂ} (book : StoredTargetGroups a N count left groups q values)
    (lt : j<count) (idx : s.indices 133000=j) (dim : s.indices 133002=count) (one : s.indices 133003=1)
    (cur : GroupLoopProgress a N values j s) :
    ∃ u f,execute (targetGroupScan left) u {s with pc:=1}=some f ∧
      groupClockPrefix groups q (a.indices 143000) j+u+2≤groupClockPrefix groups q (a.indices 143000) (j+1) ∧
      (targetGroupScan left)[f.pc]?=some (.indexAdd 133000 133000 133003 0) ∧
      f.indices 133000=j ∧ f.indices 133002=count ∧ f.indices 133003=1 ∧
      GroupLoopProgress a N values (j+1) (countedLoopBump f 133000 133003 0) := by
  let c:={s with pc:=0}
  have fr : GroupLoopFrame a c N:=⟨cur.frame.large,cur.frame.sum,cur.frame.node,cur.frame.panel,cur.frame.words⟩
  have atj : c.indices 133000=j:=idx
  have natw:=book.natural c j lt atj fr
  obtain ⟨t,g,ex,hh,clk,val,old,high,acc,node,pan⟩:=(groups j).execute_scheduled c rfl left N (q j)
    (by rw [atj];exact natw) (book.data c j lt atj fr)
  obtain ⟨go,stop⟩:=kernel_execute 133000 133002 133003 (scheduledContribution left) {s with pc:=1} g rfl t ex hh
  have width:=fr.large 143000 (by decide) (by decide) (by decide)
  have scratch:=fr.large 133011 (by decide) (by decide) (by decide)
  have sameAcc:=fr.sum
  have ht:=book.height j lt
  have stepErr (i : ℕ) (hi : i<(groups j).height) :
      ‖complexWord g.memory (a.indices 132797+2*i)-(complexWord s.memory (a.indices 132797+2*i)+values j i)‖≤1/(100000*(N:ℝ)^10):=by
    have v:=val i hi
    rw [sameAcc,book.value c j lt atj fr i hi] at v;exact v
  have kept (x : ℕ) (hx : x<a.indices 133011) (outside : x<a.indices 132797 ∨ a.indices 132797+2*(groups j).height≤x) :
      g.memory x=s.memory x:=old x (scratch ▸ hx) (sameAcc ▸ outside)
  have after:=add_blocks_at_target N (a.indices 132797) (a.indices 133011) (groups j).height j values book.room stepErr (book.zero j lt) kept cur.error
  refine ⟨_,_,go,?_,stop,(high _ (by decide) (by decide)).trans idx,(high _ (by decide) (by decide)).trans dim,
    (high _ (by decide) (by decide)).trans one,⟨?_,after⟩⟩
  · rw [width] at clk;unfold groupClockPrefix;rw [Finset.sum_range_succ];unfold groupTick;omega
  · refine ⟨?_,?_,?_,?_,?_⟩
    · intro k hk hk' ne
      simpa [countedLoopBump,relocateState,Function.update_of_ne hk'] using (high k hk ne).trans (fr.large k hk hk' ne)
    · exact acc.trans sameAcc
    · exact node.trans fr.node
    · intro side;have away : selectedPanel side≠133000:=by cases side <;> decide
      simpa [countedLoopBump,relocateState,Function.update_of_ne away] using (pan side).trans (fr.panel side)
    · intro x hx outside;exact (kept x hx (by omega)).trans (fr.words x hx outside)
end NLARootBatch.Packed
end
