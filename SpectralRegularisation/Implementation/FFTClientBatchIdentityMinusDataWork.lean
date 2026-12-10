module

/- Attributed higher-client port of BatchIdentityMinusDataWork; original guarded source
SHA256 54aba69f977ad29edb0f83003bdc91c404400f62cca192d781ece4cf6d4afab9. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientBatchIdentityMinusCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientBatchIdentityMinusData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchIdentityMinusProgram NLAFFTClientBatchIdentityMinusCalls

structure Cached (N k T A : ℕ) (s : MachineState) : Prop where
  count_eq : s.indices 47800=N
  size_eq : s.indices 47801=k
  table_eq : s.indices 47802=T
  scratch_eq : s.indices 47803=A
  stride_eq : s.indices 47807=k*k
  frontier_eq : s.indices 47808=A+2*N
  words_eq : s.indices 47809=2*N
  one_eq : s.indices 47890=1
  zero_eq : s.indices 47891=0
  two_eq : s.indices 47892=2

def slots : List ℕ := [47800,47801,47802,47803,47807,47808,47809,47890,47891,47892]

structure RowReady (N k T A row : ℕ) (s : MachineState) : Prop extends Cached N k T A s where
  row_eq : s.indices 47804=row

structure ColumnReady (N k T A row col : ℕ) (s : MachineState) : Prop extends Cached N k T A s where
  row_eq : s.indices 47804=row
  column_eq : s.indices 47805=col

theorem cached_transfer (N k T A : ℕ) (s t : MachineState) (h : Cached N k T A s)
    (hi : ∀i∈slots,t.indices i=s.indices i) : Cached N k T A t := by
  constructor
  · rw [hi 47800 (by simp [slots])];exact h.count_eq
  · rw [hi 47801 (by simp [slots])];exact h.size_eq
  · rw [hi 47802 (by simp [slots])];exact h.table_eq
  · rw [hi 47803 (by simp [slots])];exact h.scratch_eq
  · rw [hi 47807 (by simp [slots])];exact h.stride_eq
  · rw [hi 47808 (by simp [slots])];exact h.frontier_eq
  · rw [hi 47809 (by simp [slots])];exact h.words_eq
  · rw [hi 47890 (by simp [slots])];exact h.one_eq
  · rw [hi 47891 (by simp [slots])];exact h.zero_eq
  · rw [hi 47892 (by simp [slots])];exact h.two_eq

theorem cached_high_transfer (N k T A : ℕ) (s t : MachineState) (h : Cached N k T A s)
    (hi : ∀i,47800≤ i → t.indices i=s.indices i) : Cached N k T A t := by
  apply cached_transfer N k T A s t h
  intro i hm
  exact hi i (by simp [slots] at hm;omega)

theorem row_high_transfer (N k T A row : ℕ) (s t : MachineState)
    (h : RowReady N k T A row s) (hi : ∀i,47800≤ i → t.indices i=s.indices i) :
    RowReady N k T A row t := by
  exact ⟨cached_high_transfer N k T A s t h.toCached hi,
    (hi 47804 (by decide)).trans h.row_eq⟩

theorem column_high_transfer (N k T A row col : ℕ) (s t : MachineState)
    (h : ColumnReady N k T A row col s) (hi : ∀i,47800≤ i → t.indices i=s.indices i) :
    ColumnReady N k T A row col t := by
  exact ⟨cached_high_transfer N k T A s t h.toCached hi,
    (hi 47804 (by decide)).trans h.row_eq,(hi 47805 (by decide)).trans h.column_eq⟩

theorem cached_after_settings (N k T A : ℕ) (s : MachineState)
    (h : Cached N k T A s) (xs : List Assignment)
    (hx : ∀a∈xs,destination a∉slots) : Cached N k T A (run xs s) := by
  apply cached_transfer N k T A s _ h
  intro i hi
  exact run_index_outside xs s i (by intro a ha he;exact hx a ha (he ▸ hi))

theorem header_cached (N k T A : ℕ) (s : MachineState)
    (hN : s.indices 47800=N) (hk : s.indices 47801=k)
    (hT : s.indices 47802=T) (hA : s.indices 47803=A) :
    Cached N k T A (run headerAssignments s) := by
  constructor <;>
    simp [headerAssignments,run,applyAssignment,value,destination,hN,hk,hT,hA,Nat.mul_comm]

theorem header_row (N k T A : ℕ) (s : MachineState)
    (hN : s.indices 47800=N) (hk : s.indices 47801=k)
    (hT : s.indices 47802=T) (hA : s.indices 47803=A) :
    RowReady N k T A 0 (run headerAssignments s) := by
  refine ⟨header_cached N k T A s hN hk hT hA,?_⟩
  simp [headerAssignments,run,applyAssignment,value,destination]

end NLAFFTClientBatchIdentityMinusData
