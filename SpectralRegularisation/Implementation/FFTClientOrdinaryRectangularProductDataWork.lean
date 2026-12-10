module

/- Attributed higher-client port of OrdinaryRectangularProductDataWork; original guarded
source SHA256 bc0e28fa15d218baed9eaf4f4846caec7c717d251fa2647c7c42f864b5168c09. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientOrdinaryRectangularProductCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientOrdinaryRectangularProductData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientOrdinaryRectangularProductProgram NLAFFTClientOrdinaryRectangularProductCalls

structure Fixed (n k K L B : ℕ) (s : MachineState) : Prop where
  k_eq : s.indices 47000=k
  n_eq : s.indices 47001=n
  K_eq : s.indices 47002=K
  L_eq : s.indices 47003=L
  B_eq : s.indices 47004=B
  stride_eq : s.indices 47010=2*k
  product_eq : s.indices 47011=k*n
  words_eq : s.indices 47012=2*k*n
  end_eq : s.indices 47013=B+2*k*n
  one_eq : s.indices 47100=1
  zero_eq : s.indices 47101=0
  two_eq : s.indices 47102=2

def fixedSlots : List ℕ := [47000,47001,47002,47003,47004,47010,47011,47012,47013,47100,47101,47102]

structure RowReady (n k K L B row : ℕ) (s : MachineState) : Prop extends Fixed n k K L B s where
  row_eq : s.indices 47005=row
  left_eq : s.indices 47007=K+2*row*k
  output_eq : s.indices 47009=B+2*row*n

structure ColumnReady (n k K L B row col : ℕ) (s : MachineState) : Prop extends Fixed n k K L B s where
  row_eq : s.indices 47005=row
  column_eq : s.indices 47006=col
  left_eq : s.indices 47007=K+2*row*k
  right_eq : s.indices 47008=L+2*col
  output_eq : s.indices 47009=B+2*(row*n+col)

theorem fixed_transfer (n k K L B : ℕ) (s t : MachineState)
    (h : Fixed n k K L B s) (hi : ∀i∈fixedSlots,t.indices i=s.indices i) :
    Fixed n k K L B t := by
  constructor
  · rw [hi 47000 (by simp [fixedSlots])];exact h.k_eq
  · rw [hi 47001 (by simp [fixedSlots])];exact h.n_eq
  · rw [hi 47002 (by simp [fixedSlots])];exact h.K_eq
  · rw [hi 47003 (by simp [fixedSlots])];exact h.L_eq
  · rw [hi 47004 (by simp [fixedSlots])];exact h.B_eq
  · rw [hi 47010 (by simp [fixedSlots])];exact h.stride_eq
  · rw [hi 47011 (by simp [fixedSlots])];exact h.product_eq
  · rw [hi 47012 (by simp [fixedSlots])];exact h.words_eq
  · rw [hi 47013 (by simp [fixedSlots])];exact h.end_eq
  · rw [hi 47100 (by simp [fixedSlots])];exact h.one_eq
  · rw [hi 47101 (by simp [fixedSlots])];exact h.zero_eq
  · rw [hi 47102 (by simp [fixedSlots])];exact h.two_eq

theorem fixed_high_transfer (n k K L B : ℕ) (s t : MachineState)
    (h : Fixed n k K L B s) (hi : ∀i,47000≤ i → t.indices i=s.indices i) :
    Fixed n k K L B t := by
  apply fixed_transfer n k K L B s t h
  intro i hm
  exact hi i (by simp [fixedSlots] at hm;omega)

theorem column_high_transfer (n k K L B row col : ℕ) (s t : MachineState)
    (h : ColumnReady n k K L B row col s)
    (hi : ∀i,47000≤ i → t.indices i=s.indices i) :
    ColumnReady n k K L B row col t := by
  refine ⟨fixed_high_transfer n k K L B s t h.toFixed hi,?_,?_,?_,?_,?_⟩
  · rw [hi 47005 (by decide)];exact h.row_eq
  · rw [hi 47006 (by decide)];exact h.column_eq
  · rw [hi 47007 (by decide)];exact h.left_eq
  · rw [hi 47008 (by decide)];exact h.right_eq
  · rw [hi 47009 (by decide)];exact h.output_eq

theorem fixed_after_settings (n k K L B : ℕ) (s : MachineState)
    (h : Fixed n k K L B s) (xs : List Assignment)
    (hx : ∀a∈xs,destination a∉fixedSlots) :
    Fixed n k K L B (run xs s) := by
  apply fixed_transfer n k K L B s _ h
  intro i hi
  exact run_index_outside xs s i (by intro a ha he;exact hx a ha (he ▸ hi))

theorem fixed_header (n k K L B : ℕ) (s : MachineState)
    (hk : s.indices 47000=k) (hn : s.indices 47001=n)
    (hK : s.indices 47002=K) (hL : s.indices 47003=L) (hB : s.indices 47004=B) :
    Fixed n k K L B (run headerAssignments s) := by
  constructor <;>
    simp [headerAssignments,run,applyAssignment,value,destination,hk,hn,hK,hL,hB,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem row_header (n k K L B : ℕ) (s : MachineState)
    (hk : s.indices 47000=k) (hn : s.indices 47001=n)
    (hK : s.indices 47002=K) (hL : s.indices 47003=L) (hB : s.indices 47004=B) :
    RowReady n k K L B 0 (run headerAssignments s) := by
  refine ⟨fixed_header n k K L B s hk hn hK hL hB,?_,?_,?_⟩ <;>
    simp [headerAssignments,run,applyAssignment,value,destination,hk,hn,hK,hL,hB]

end NLAFFTClientOrdinaryRectangularProductData
