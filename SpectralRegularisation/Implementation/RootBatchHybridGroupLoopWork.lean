module

public import SpectralRegularisation.Implementation.RootBatchHybridRowFrameWork
public import SpectralRegularisation.Implementation.RootBatchGatherLoopWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLALocalIterationMixedMomentLoopCode NLARootBatch.Gather NLABalancedRecoveryStageSequence

def hybridScan := code 132752 132701 132758 hybridRow
def scanFee (flag : ℕ→Bool) (r j : ℕ) := 84*j+∑ k∈Finset.range j,if flag k then 18*r else 0

theorem scan_fee_bound (N r : ℕ) (flag : ℕ→Bool)
    (unique : ∀ i<N,∀ j<N,flag i=true → flag j=true → i=j) : scanFee flag r N≤84*N+18*r := by
  classical
  unfold scanFee
  by_cases existsHit : ∃ i<N,flag i=true
  · obtain ⟨i,hi,yes⟩:=existsHit
    have eq : ∀ j∈Finset.range N,(if flag j then 18*r else 0)=(if j=i then 18*r else 0):=by
      intro j hj;by_cases same : j=i
      · subst j;simp [yes]
      · have no : flag j=false:=by
          cases h : flag j
          · rfl
          · exact False.elim (same (unique j (Finset.mem_range.mp hj) i hi h yes))
        simp [same,no]
    rw [Finset.sum_congr rfl eq];simp [Finset.mem_range.mpr hi]
  · have no (j : ℕ) (hj : j∈Finset.range N) : flag j=false:=by
      cases h : flag j
      · rfl
      · exact False.elim (existsHit ⟨j,Finset.mem_range.mp hj,h⟩)
    have z : (∑ j∈Finset.range N,if flag j then 18*r else 0)=0:=Finset.sum_eq_zero (fun j hj=>by simp [no j hj])
    rw [z];omega

/-- Costed loop for the actual fixed row code. Invariants can include
already-written coordinate pairs and the complete original input prefix. -/
theorem execute_hybrid_scan (a : MachineState) (pc : a.pc=0) (N r : ℕ) (nword : a.indices 132701=N)
    (start : a.indices 132752=0) (one : a.indices 132758=1) (flag : ℕ→Bool)
    (unique : ∀ i<N,∀ j<N,flag i=true → flag j=true → i=j)
    (Inv : ℕ→MachineState→Prop) (initial : Inv 0 a)
    (each : ∀ (j : ℕ) (s : MachineState),j<N → s.pc=0 → s.indices 132752=j → s.indices 132701=N → s.indices 132758=1 →
      Inv j s → ∃ t f,execute hybridRow t {s with pc:=0}=some f ∧ Halted hybridRow f ∧
        t≤82+(if flag j then 18*r else 0) ∧ Inv (j+1) (countedLoopBump (relocateState 1 f) 132752 132758 0)) :
    ∃ t f,execute hybridScan t a=some f ∧ Halted hybridScan f ∧
      f.indices 132752=N ∧ Inv N {f with pc:=0} ∧ t≤84*N+18*r+1 := by
  have body (j : ℕ) (s : MachineState) (lt : j<N) (hp : s.pc=0) (id : s.indices 132752=j)
      (dim : s.indices 132701=N) (un : s.indices 132758=1) (cur : Inv j s) :
      ∃ t b,execute hybridScan t {s with pc:=1}=some b ∧ scanFee flag r j+t+2≤scanFee flag r (j+1) ∧
        hybridScan[b.pc]?=some (.indexAdd 132752 132752 132758 0) ∧ b.indices 132752=j ∧
        b.indices 132701=N ∧ b.indices 132758=1 ∧ Inv (j+1) (countedLoopBump b 132752 132758 0) := by
    obtain ⟨t,f,run,h,clock,next⟩:=each j s lt hp id dim un cur
    obtain ⟨ex,hh⟩:=kernel_execute 132752 132701 132758 hybridRow {s with pc:=1} f rfl t run h
    obtain ⟨_,ix,_⟩:=hybrid_registers run
    refine ⟨t,_,ex,?_,hh,(ix _ (by decide)).trans id,(ix _ (by decide)).trans dim,(ix _ (by decide)).trans un,next⟩
    unfold scanFee;rw [Finset.sum_range_succ,Nat.mul_succ];omega
  obtain ⟨t,f,run,stop,final,_,_,done,clock⟩:=counted_by_cost hybridScan 132752 132701 132758 0 1 (hybridRow.length+1) N
    (scanFee flag r) (by decide) (by decide) (guard_at ..) Inv body N 0 a (by omega) pc start nword one initial
  have fee:=scan_fee_bound N r flag unique
  have initFee : scanFee flag r 0=0:=by simp [scanFee]
  exact ⟨t,f,run,code_halted _ _ _ _ _ stop,final,done,by omega⟩
end NLARootBatch.Packed
end
