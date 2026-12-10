module

/- Attributed higher-client port of ReferenceCauchyPencilKTableDataWork; original guarded
source SHA256 3bfbda98d368e7073bc07533359bd1018464a68589a467cbffbf1ca1300e0184. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKTableCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilKTableData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientReferenceCauchyPencilKTableProgram NLAFFTClientReferenceCauchyPencilKTableCalls

structure Cached (n k lambda K L R B : ℕ) (s : MachineState) : Prop where
  n_eq : s.indices 47600=n
  k_eq : s.indices 47601=k
  lambda_eq : s.indices 47602=lambda
  K_eq : s.indices 47603=K
  L_eq : s.indices 47604=L
  R_eq : s.indices 47605=R
  B_eq : s.indices 47606=B
  zero_eq : s.indices 47690=0

def slots : List ℕ := [47600,47601,47602,47603,47604,47605,47606,47690]

theorem cached_transfer (n k lambda K L R B : ℕ) (s t : MachineState)
    (h : Cached n k lambda K L R B s) (hi : ∀i∈slots,t.indices i=s.indices i) :
    Cached n k lambda K L R B t := by
  constructor
  · rw [hi 47600 (by simp [slots])];exact h.n_eq
  · rw [hi 47601 (by simp [slots])];exact h.k_eq
  · rw [hi 47602 (by simp [slots])];exact h.lambda_eq
  · rw [hi 47603 (by simp [slots])];exact h.K_eq
  · rw [hi 47604 (by simp [slots])];exact h.L_eq
  · rw [hi 47605 (by simp [slots])];exact h.R_eq
  · rw [hi 47606 (by simp [slots])];exact h.B_eq
  · rw [hi 47690 (by simp [slots])];exact h.zero_eq

theorem cached_high_transfer (n k lambda K L R B : ℕ) (s t : MachineState)
    (h : Cached n k lambda K L R B s) (hi : ∀i,47200≤ i → t.indices i=s.indices i) :
    Cached n k lambda K L R B t := by
  apply cached_transfer n k lambda K L R B s t h
  intro i hm
  exact hi i (by simp [slots] at hm;omega)

theorem product_arguments (radix n k lambda K L R B : ℕ) (s : MachineState)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B) :
    let t:=prepared radix 0 1 productAssignments s
    Cached n k lambda K L R B t ∧
    t.indices 47000=k ∧ t.indices 47001=n ∧ t.indices 47002=K ∧
    t.indices 47003=L ∧ t.indices 47004=B := by
  dsimp only
  constructor
  · constructor <;>
      simp [prepared_index,productAssignments,run,applyAssignment,value,destination,
        hn,hk,hlambda,hK,hL,hR,hB]
  · simp [prepared_index,productAssignments,run,applyAssignment,value,destination,
      hn,hk,hK,hL,hB]

theorem table_arguments (radix n k lambda K L R B : ℕ) (s : MachineState)
    (h : Cached n k lambda K L R B s) (hfront : s.indices 16=B+2*k*n) :
    let t:=prepared radix 2 3 tableAssignments s
    Cached n k lambda K L R B t ∧
    t.indices 43600=n ∧ t.indices 43601=k ∧ t.indices 43604=lambda ∧
    t.indices 43605=B ∧ t.indices 43606=R ∧ t.indices 43607=B+2*k*n ∧
    t.indices 47607=B+2*k*n := by
  dsimp only
  constructor
  · constructor <;>
      simp [prepared_index,tableAssignments,run,applyAssignment,value,destination,
        h.n_eq,h.k_eq,h.lambda_eq,h.K_eq,h.L_eq,h.R_eq,h.B_eq,h.zero_eq]
  · simp [prepared_index,tableAssignments,run,applyAssignment,value,destination,
      h.n_eq,h.k_eq,h.lambda_eq,h.K_eq,h.L_eq,h.R_eq,h.B_eq,h.zero_eq,hfront]

theorem setting_high (radix b next : ℕ) (xs : List Assignment) (s : MachineState)
    (hx : xs=productAssignments ∨ xs=tableAssignments)
    (i : ℕ) (hi : 47700≤ i) :
    (prepared radix b next xs s).indices i=s.indices i := by
  apply prepared_high
  intro a ha
  have hd : ∀a∈xs,destination a < 47700 := by
    rcases hx with rfl|rfl <;> simp [productAssignments,tableAssignments,destination]
  have hda:=hd a ha
  omega

theorem prepared_pc (radix b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared radix b next xs s).pc=address radix next := rfl

end NLAFFTClientReferenceCauchyPencilKTableData
