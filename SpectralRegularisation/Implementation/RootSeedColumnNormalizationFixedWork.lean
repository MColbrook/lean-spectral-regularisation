module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationStateWork

@[expose] public section

/-! Stable raw loop metadata and the exact normalization/scaling ABI.
All protected indices are beyond every borrowed kernel's scratch range. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationFixed
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootSeedColumnNormalizationProgram NLARootSeedColumnNormalizationState

def FixedIndex (i : ℕ) : Prop :=
  i=103020 ∨ i=103021 ∨ i=103022 ∨ i=103023 ∨ i=103024 ∨
  i=103090 ∨ i=103091 ∨ i=103092 ∨ i=103007

structure Fixed (n source output dual factors : ℕ) (s : MachineState) : Prop where
  count : s.indices 103020=n
  source_word : s.indices 103021=source
  output_word : s.indices 103022=output
  dual_word : s.indices 103023=dual
  factors_word : s.indices 103024=factors
  zero : s.indices 103090=0
  one : s.indices 103091=1
  two : s.indices 103092=2
  row_width : s.indices 103007=2*n

theorem Fixed.transfer {n source output dual factors : ℕ} {s t : MachineState}
    (h : Fixed n source output dual factors s)
    (hf : ∀ i,FixedIndex i → t.indices i=s.indices i) :
    Fixed n source output dual factors t := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | exact (hf _ (by unfold FixedIndex;omega)).trans h.count
    | exact (hf _ (by unfold FixedIndex;omega)).trans h.source_word
    | exact (hf _ (by unfold FixedIndex;omega)).trans h.output_word
    | exact (hf _ (by unfold FixedIndex;omega)).trans h.dual_word
    | exact (hf _ (by unfold FixedIndex;omega)).trans h.factors_word
    | exact (hf _ (by unfold FixedIndex;omega)).trans h.zero
    | exact (hf _ (by unfold FixedIndex;omega)).trans h.one
    | exact (hf _ (by unfold FixedIndex;omega)).trans h.two
    | exact (hf _ (by unfold FixedIndex;omega)).trans h.row_width

theorem fixed_index_bounds (i : ℕ) (hi : FixedIndex i) :
    103000 ≤ i ∧ i < 104000 := by
  unfold FixedIndex at hi
  omega

theorem row_values (n source output dual factors j : ℕ) (s : MachineState)
    (h : Fixed n source output dual factors s) (hJ : s.indices 103003=j) :
    (rowState s).indices 59000=n ∧
    (rowState s).indices 59001=source+2*n*j ∧
    (rowState s).indices 59002=1 ∧
    (rowState s).indices 59600=output+2*n*j ∧
    (rowState s).indices 103008=dual+2*n*j ∧
    (rowState s).indices 103010=factors+2*j ∧
    (rowState s).indices 103011=factors+2*j+1 := by
  simp [rowState,h.count,h.source_word,h.output_word,h.dual_word,h.factors_word,
    h.zero,h.one,h.two,h.row_width,hJ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem row_fixed (n source output dual factors : ℕ) (s : MachineState)
    (h : Fixed n source output dual factors s) :
    Fixed n source output dual factors (rowState s) := by
  apply h.transfer
  intro i hi
  unfold FixedIndex at hi
  rcases hi with h0|h0|h0|h0|h0|h0|h0|h0|h0 <;> subst i <;> simp [rowState]

theorem scale_fixed (n source output dual factors : ℕ) (s : MachineState)
    (h : Fixed n source output dual factors s) :
    Fixed n source output dual factors (scaleState s) := by
  apply h.transfer
  intro i hi
  have hb:=fixed_index_bounds i hi
  simp [scaleState,show i ≠ 15 by omega,show i ≠ 16 by omega]

theorem factor_fixed (n source output dual factors : ℕ) (s : MachineState)
    (h : Fixed n source output dual factors s) :
    Fixed n source output dual factors (factorState s) := h.transfer (fun _ _ => rfl)

theorem advance_fixed (n source output dual factors : ℕ) (s : MachineState)
    (h : Fixed n source output dual factors s) :
    Fixed n source output dual factors (advanceState s) := by
  apply h.transfer
  intro i hi
  unfold FixedIndex at hi
  have hn : i ≠ 103003 := by omega
  simp [advanceState,hn]

theorem row_index_frame (s : MachineState) (i : ℕ) (hi : 90000 ≤ i)
    (hout : i < 103000 ∨ 104000 ≤ i) : (rowState s).indices i=s.indices i := by
  simp [rowState,show i ≠ 103004 by omega,show i ≠ 59001 by omega,
    show i ≠ 59600 by omega,show i ≠ 103008 by omega,show i ≠ 103009 by omega,
    show i ≠ 103010 by omega,show i ≠ 103011 by omega,show i ≠ 59000 by omega,
    show i ≠ 59002 by omega]

end NLARootSeedColumnNormalizationFixed
end
