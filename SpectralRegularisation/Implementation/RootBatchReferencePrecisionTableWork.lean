module

public import SpectralRegularisation.Implementation.RootBatchReferencePrecisionPrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.ReferencePrecisionMachine
open DeterministicSpectralRegularisation NLARootBatch.ReferencePrecision
open scoped BigOperators

def fillTicks (L : ℕ) (weights : ℕ→ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, (3*recordLevel L (weights i)+16)

theorem prefix_execution (initial : MachineState) (weights : ℕ→ℕ) (pc : initial.pc=0)
    (separate : initial.indices 114012+initial.indices 0 ≤ initial.indices 31)
    (read : ∀ i, i < initial.indices 0 → initial.memory (initial.indices 114012+i)=(weights i:ℝ))
    (j : ℕ) (bound : j ≤ initial.indices 0) :
    ∃ s, execute program (8+fillTicks (initial.indices 91010) weights j) initial=some s ∧
      Prefix initial weights j s := by
  induction j with
  | zero =>
    exact ⟨initialized initial,by simpa [fillTicks] using setup initial pc,prefix_start initial weights⟩
  | succ j ih =>
    have next : j < initial.indices 0 := by omega
    obtain ⟨s,ex,h⟩ := ih next.le
    obtain ⟨more,kept⟩ := prefix_step h next separate read
    refine ⟨_,?_,kept⟩
    rw [fillTicks,Finset.sum_range_succ,←Nat.add_assoc,execute_add]
    change execute program (8+fillTicks (initial.indices 91010) weights j) initial >>= _ = _
    rw [ex]
    exact more

structure Table (initial : MachineState) (weights : ℕ→ℕ) (s : MachineState) : Prop where
  count : s.indices 114310=initial.indices 0
  source : s.indices 114311=initial.indices 31
  scratch : s.indices 114312=initial.indices 31+3*initial.indices 0
  frontier : s.indices 31=initial.indices 31+6*initial.indices 0
  rows : ∀ i, i < initial.indices 0 →
    rowWords s.memory (initial.indices 31) i (initial.indices 91010) (weights i)
  memory : ∀ x, x < initial.indices 31 ∨ initial.indices 31+3*initial.indices 0≤x →
    s.memory x=initial.memory x
  indices : ∀ i, outside i → i≠31 → i≠114310 → i≠114311 → i≠114312 → s.indices i=initial.indices i
  registers : ∀ i, outside i → s.registers i=initial.registers i

theorem table_execution (initial : MachineState) (weights : ℕ→ℕ) (pc : initial.pc=0)
    (separate : initial.indices 114012+initial.indices 0 ≤ initial.indices 31)
    (read : ∀ i, i < initial.indices 0 → initial.memory (initial.indices 114012+i)=(weights i:ℝ)) :
    ∃ s, execute program (16+fillTicks (initial.indices 91010) weights (initial.indices 0)) initial=some s ∧
      Halted program s ∧ Table initial weights s := by
  obtain ⟨a,ea,h⟩ := prefix_execution initial weights pc separate read _ le_rfl
  have n := h.indices 0 (by decide)
  have first := h.indices 31 (by decide)
  have stop : a.indices 0 ≤ a.indices 171000 := by rw [n,h.counter]
  obtain ⟨ef,hf⟩ := finish a h.pc stop
  refine ⟨finished a,?_,hf,?_,?_,?_,?_,h.rows,h.memory,?_,h.registers⟩
  · rw [show 16+fillTicks (initial.indices 91010) weights (initial.indices 0)=
        8+fillTicks (initial.indices 91010) weights (initial.indices 0)+8 by omega,execute_add,ea,Option.bind_some]
    exact ef
  · simpa [finished,writeI] using n
  · simpa [finished,writeI] using first
  · simpa [finished,writeI] using h.cursor
  · simp [finished,writeI,h.cursor,n]
    omega
  · intro i hi ne31 neCount neSrc neDst
    unfold outside at hi
    simpa [finished,writeI,Function.update_apply,ne31,neCount,neSrc,neDst,show i≠171004 by omega] using h.indices i hi

theorem table_clock (n L : ℕ) (weights : ℕ→ℕ)
    (total : ∑ i : Fin n, recordBits L (weights i) ≤ 322*n*L) (hL : 1≤L) :
    16+fillTicks L weights n ≤ 16+982*n*L := by
  have levels : ∑ i ∈ Finset.range n, recordLevel L (weights i) ≤
      ∑ i ∈ Finset.range n, recordBits L (weights i) := Finset.sum_le_sum fun i _ =>
    Nat.le_of_lt (show recordLevel L (weights i) < 2^recordLevel L (weights i) from Nat.lt_two_pow_self)
  have all : ∑ i ∈ Finset.range n, recordBits L (weights i) ≤ 322*n*L := by
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => recordBits L (weights i)) n]
    exact total
  have nL : n ≤ n*L := by simpa using Nat.mul_le_mul_left n hL
  unfold fillTicks
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  simp
  nlinarith only [levels,all,nL]

end NLARootBatch.ReferencePrecisionMachine
end
