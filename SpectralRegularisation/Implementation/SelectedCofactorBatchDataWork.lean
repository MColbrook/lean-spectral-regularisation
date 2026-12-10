module

public import SpectralRegularisation.Implementation.SelectedCofactorBatchCallsWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchLayoutWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLASelectedCofactorBatchLayout

structure Cached (k count table output : ℕ) (s : MachineState) : Prop where
  k_eq : s.indices 56000=k
  count_eq : s.indices 56001=count
  table_eq : s.indices 56002=table
  output_eq : s.indices 56003=output
  work_eq : s.indices 56004=workBase count k output
  end_eq : s.indices 56005=finalEnd count k output
  vectorWords_eq : s.indices 56010=2*k
  matrixWords_eq : s.indices 56012=2*k*k
  zero_eq : s.indices 56090=0
  one_eq : s.indices 56091=1
  two_eq : s.indices 56092=2
  four_eq : s.indices 56093=4

def cachedSlots : List ℕ :=
  [56000,56001,56002,56003,56004,56005,56010,56012,56090,56091,56092,56093]

structure Ready (k count table output node : ℕ) (s : MachineState) : Prop
    extends Cached k count table output s where
  node_eq : s.indices 56007=node
  matrix_eq : s.indices 56008=matrixBase k table node
  row_eq : s.indices 56009=rowBase k output node

theorem cached_transfer (k count table output : ℕ) (s t : MachineState)
    (h : Cached k count table output s)
    (hi : ∀i∈cachedSlots,t.indices i=s.indices i) : Cached k count table output t := by
  constructor
  · rw [hi 56000 (by simp [cachedSlots])];exact h.k_eq
  · rw [hi 56001 (by simp [cachedSlots])];exact h.count_eq
  · rw [hi 56002 (by simp [cachedSlots])];exact h.table_eq
  · rw [hi 56003 (by simp [cachedSlots])];exact h.output_eq
  · rw [hi 56004 (by simp [cachedSlots])];exact h.work_eq
  · rw [hi 56005 (by simp [cachedSlots])];exact h.end_eq
  · rw [hi 56010 (by simp [cachedSlots])];exact h.vectorWords_eq
  · rw [hi 56012 (by simp [cachedSlots])];exact h.matrixWords_eq
  · rw [hi 56090 (by simp [cachedSlots])];exact h.zero_eq
  · rw [hi 56091 (by simp [cachedSlots])];exact h.one_eq
  · rw [hi 56092 (by simp [cachedSlots])];exact h.two_eq
  · rw [hi 56093 (by simp [cachedSlots])];exact h.four_eq

theorem cached_high_transfer (k count table output : ℕ) (s t : MachineState)
    (h : Cached k count table output s)
    (hi : ∀i,56000 ≤ i → t.indices i=s.indices i) : Cached k count table output t := by
  apply cached_transfer k count table output s t h
  intro i hm
  exact hi i (by simp [cachedSlots] at hm;omega)

theorem ready_high_transfer (k count table output node : ℕ) (s t : MachineState)
    (h : Ready k count table output node s)
    (hi : ∀i,56000 ≤ i → t.indices i=s.indices i) : Ready k count table output node t := by
  refine ⟨cached_high_transfer k count table output s t h.toCached hi,?_,?_,?_⟩
  · rw [hi 56007 (by decide)];exact h.node_eq
  · rw [hi 56008 (by decide)];exact h.matrix_eq
  · rw [hi 56009 (by decide)];exact h.row_eq

theorem ready_at_pc (k count table output node pc : ℕ) (s : MachineState)
    (h : Ready k count table output node s) :
    Ready k count table output node {s with pc:=pc} :=
  ready_high_transfer k count table output node s _ h (fun _ _=>rfl)

theorem cached_after_settings (k count table output : ℕ) (s : MachineState)
    (h : Cached k count table output s) (xs : List Assignment)
    (hx : ∀a∈xs,destination a∉cachedSlots) : Cached k count table output (run xs s) := by
  apply cached_transfer k count table output s _ h
  intro i hi
  exact run_index_outside xs s i (by intro a ha he;exact hx a ha (he ▸ hi))

end NLASelectedCofactorBatchData
