module

public import SpectralRegularisation.Implementation.RootBatchReferencePrecisionCellWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.ReferencePrecisionMachine
open DeterministicSpectralRegularisation NLARootBatch.ReferencePrecision

def rowWords (mem : ℕ → ℝ) (start i L w : ℕ) : Prop :=
  mem (start+3*i) = -(recordLevel L w : ℝ) ∧
  mem (start+3*i+1) = (i : ℝ) ∧ mem (start+3*i+2) = (recordBits L w : ℝ)

abbrev outside (i : ℕ) : Prop := i < 171000 ∨ 171005 < i

structure Prefix (initial : MachineState) (weights : ℕ→ℕ) (j : ℕ) (s : MachineState) : Prop where
  pc : s.pc=8
  counter : s.indices 171000=j
  cursor : s.indices 171002=initial.indices 31+3*j
  one : s.indices 171001=1
  base : s.registers 171000=(sharedBits (initial.indices 91010) : ℝ)
  indices : ∀ i, outside i → s.indices i=initial.indices i
  registers : ∀ i, outside i → s.registers i=initial.registers i
  rows : ∀ i, i < j → rowWords s.memory (initial.indices 31) i (initial.indices 91010) (weights i)
  memory : ∀ x, x < initial.indices 31 ∨ initial.indices 31+3*j≤x → s.memory x=initial.memory x

theorem prefix_start (initial : MachineState) (weights : ℕ→ℕ) :
    Prefix initial weights 0 (initialized initial) := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [initialized,writeI]
  · simp [initialized,writeI]
  · simp [initialized,writeI]
  · simp [initialized,sharedBits,Nat.add_comm]
  · intro i h
    unfold outside at h
    simp [initialized,writeI,Function.update_apply,show i≠171000 by omega,show i≠171001 by omega,
      show i≠171002 by omega,show i≠171004 by omega,show i≠171005 by omega]
  · intro i h
    unfold outside at h
    simp [initialized,Function.update_apply,show i≠171000 by omega]
  · intro i hi
    omega
  · intro x _
    rfl

theorem prefix_step {initial s : MachineState} {weights : ℕ→ℕ} {j : ℕ}
    (h : Prefix initial weights j s) (valid : j < initial.indices 0)
    (separate : initial.indices 114012 + initial.indices 0 ≤ initial.indices 31)
    (read : ∀ i, i < initial.indices 0 → initial.memory (initial.indices 114012+i)=(weights i:ℝ)) :
    let L:=initial.indices 91010
    let l:=recordLevel L (weights j)
    execute program (3*l+16) s = some (afterRow s l) ∧ Prefix initial weights (j+1) (afterRow s l) := by
  intro L l
  have jc := h.counter
  have dest := h.cursor
  have nword:=h.indices 0 (by decide)
  have wptr:=h.indices 114012 (by decide)
  have next : s.indices 171000 < s.indices 0 := by omega
  have wmem : s.memory (s.indices 114012+s.indices 171000)=(weights j:ℝ) := by
    rw [wptr,h.counter,h.memory _ (Or.inl (by omega))]
    exact read j valid
  have rr:=row_state s l
  obtain ⟨rp,rc,rd,ri,rg,rm⟩:=rr
  refine ⟨row_execution s L (weights j) h.pc next h.one h.base wmem,
    rp,by omega,by omega,(ri _ (by decide) (by decide) (by decide)).trans h.one,
    (rg _ (by decide)).trans h.base,?_,?_,?_,?_⟩
  · intro i hi
    apply Eq.trans _ (h.indices i hi)
    unfold outside at hi
    exact ri i (by omega) (by omega) (by omega)
  · intro i hi
    exact (rg i (by unfold outside at hi;omega)).trans (h.registers i hi)
  · intro i hi
    by_cases last : i=j
    · subst i
      have row:=words_three s.memory (s.indices 171002) (-(l:ℝ)) (s.indices 171000:ℝ) ((2:ℝ)^l)
      rw [h.cursor,h.counter] at row
      simpa [rowWords,rm,h.cursor,h.counter,recordBits,l,L] using row
    · have prev:=h.rows i (by omega)
      have same (x : ℕ) (hx : x < s.indices 171002) : (afterRow s l).memory x=s.memory x := by
        rw [rm];exact words_frame _ _ _ _ _ _ (Or.inl hx)
      unfold rowWords at prev ⊢
      rw [same _ (by omega),same _ (by omega),same _ (by omega)]
      exact prev
  · intro x hx
    rw [rm,words_frame _ _ _ _ _ x (by omega)]
    exact h.memory x (by omega)

end NLARootBatch.ReferencePrecisionMachine
end
