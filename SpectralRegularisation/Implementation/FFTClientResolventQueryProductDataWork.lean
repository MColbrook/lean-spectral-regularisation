module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryProductDataWork; original source SHA256
8d4957139d8b6d90f2312e64d14fcf1dbd92212d0bbd726de20b861f979ba8fc. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryProductCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryProductData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientResolventQueryProductProgram NLAFFTClientResolventQueryProductCalls

structure Cached (n k p count queries lambda K L R B : ℕ) (s : MachineState) : Prop where
  n_eq : s.indices 47600=n
  k_eq : s.indices 47601=k
  lambda_eq : s.indices 47602=lambda
  K_eq : s.indices 47603=K
  L_eq : s.indices 47604=L
  R_eq : s.indices 47605=R
  B_eq : s.indices 47606=B
  p_eq : s.indices 47608=p
  count_eq : s.indices 47609=count
  queries_eq : s.indices 47610=queries
  zero_eq : s.indices 47690=0

def slots : List ℕ := [47600,47601,47602,47603,47604,47605,47606,47608,47609,47610,47690]

theorem cached_transfer (n k p count queries lambda K L R B : ℕ) (s t : MachineState)
    (h : Cached n k p count queries lambda K L R B s)
    (hi : ∀i∈slots,t.indices i=s.indices i) :
    Cached n k p count queries lambda K L R B t := by
  constructor
  · rw [hi 47600 (by simp [slots])];exact h.n_eq
  · rw [hi 47601 (by simp [slots])];exact h.k_eq
  · rw [hi 47602 (by simp [slots])];exact h.lambda_eq
  · rw [hi 47603 (by simp [slots])];exact h.K_eq
  · rw [hi 47604 (by simp [slots])];exact h.L_eq
  · rw [hi 47605 (by simp [slots])];exact h.R_eq
  · rw [hi 47606 (by simp [slots])];exact h.B_eq
  · rw [hi 47608 (by simp [slots])];exact h.p_eq
  · rw [hi 47609 (by simp [slots])];exact h.count_eq
  · rw [hi 47610 (by simp [slots])];exact h.queries_eq
  · rw [hi 47690 (by simp [slots])];exact h.zero_eq

theorem cached_high_transfer (n k p count queries lambda K L R B : ℕ)
    (s t : MachineState) (h : Cached n k p count queries lambda K L R B s)
    (hi : ∀i,47200≤ i → t.indices i=s.indices i) :
    Cached n k p count queries lambda K L R B t := by
  apply cached_transfer n k p count queries lambda K L R B s t h
  intro i hm
  exact hi i (by simp [slots] at hm;omega)

theorem product_arguments (onLeft : Bool) (radix n k p count queries lambda K L R B : ℕ)
    (s : MachineState) (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hp : s.indices 47608=p) (hc : s.indices 47609=count)
    (hq : s.indices 47610=queries) :
    let t:=prepared onLeft radix 0 1 (productAssignments onLeft) s
    Cached n k p count queries lambda K L R B t ∧
    t.indices 47014=productRows onLeft n k ∧ t.indices 47000=p ∧
    t.indices 47001=productCols onLeft n k ∧ t.indices 47002=K ∧
    t.indices 47003=L ∧ t.indices 47004=B := by
  dsimp only
  constructor
  · constructor <;> cases onLeft <;>
      simp [prepared_index,productAssignments,run,applyAssignment,value,destination,
        hn,hk,hlambda,hK,hL,hR,hB,hp,hc,hq]
  · cases onLeft <;>
      simp [prepared_index,productAssignments,productRows,productCols,run,applyAssignment,
        value,destination,hn,hk,hK,hL,hB,hp]

theorem table_arguments (onLeft : Bool) (radix n k p count queries lambda K L R B : ℕ)
    (s : MachineState) (h : Cached n k p count queries lambda K L R B s)
    (hfront : s.indices 16=B+2*k*n) :
    let t:=prepared onLeft radix 2 3 (tableAssignments onLeft) s
    Cached n k p count queries lambda K L R B t ∧
    t.indices 43600=n ∧ t.indices 43601=k ∧ t.indices 43604=lambda ∧
    t.indices 43605=(if onLeft then B else R) ∧
    t.indices 43606=(if onLeft then R else B) ∧
    t.indices 43607=B+2*k*n ∧ t.indices 47607=B+2*k*n ∧
    t.indices 44000=count ∧ t.indices 44001=queries := by
  dsimp only
  constructor
  · constructor <;> cases onLeft <;>
      simp [prepared_index,tableAssignments,run,applyAssignment,value,destination,
        h.n_eq,h.k_eq,h.lambda_eq,h.K_eq,h.L_eq,h.R_eq,h.B_eq,h.p_eq,h.count_eq,
        h.queries_eq,h.zero_eq]
  · cases onLeft <;>
      simp [prepared_index,tableAssignments,run,applyAssignment,value,destination,
        h.n_eq,h.k_eq,h.lambda_eq,h.K_eq,h.L_eq,h.R_eq,h.B_eq,h.p_eq,h.count_eq,
        h.queries_eq,h.zero_eq,hfront]

theorem setting_high (onLeft : Bool) (radix b next : ℕ) (xs : List Assignment)
    (s : MachineState) (hx : xs=productAssignments onLeft ∨ xs=tableAssignments onLeft)
    (i : ℕ) (hi : 47700≤ i) :
    (prepared onLeft radix b next xs s).indices i=s.indices i := by
  apply prepared_high
  intro a ha
  have hd : ∀a∈xs,destination a<47700 := by
    rcases hx with rfl|rfl <;> simp [productAssignments,tableAssignments,destination]
  have hda:=hd a ha
  omega

theorem prepared_pc (onLeft : Bool) (radix b next : ℕ) (xs : List Assignment)
    (s : MachineState) :
    (prepared onLeft radix b next xs s).pc=address onLeft radix next := rfl

end NLAFFTClientResolventQueryProductData
