module

public import SpectralRegularisation.Implementation.RootBatchReferenceHeapLookupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry

/-- A sentinel leaf at n ensures that an empty cell, the last occupied
cell and an empty suffix all have correct half-open ranges. -/
theorem lower_position_cut (keys:ℕ→ℝ) (z:ℝ) (H n:ℕ) (order:Monotone keys) (room:n<2^H) (stop:z≤keys n):
    let a:=lowerPosition keys z H 0
    a≤n ∧ (∀ i:ℕ, i<a ↔ keys i<z):=by
  intro a
  have out:=lower_position_correct keys z H 0 order
  have sharp:z≤keys a:=out.2 ⟨n,Nat.zero_le _,by simpa using room,stop⟩
  have before (i:ℕ) (lt:i<a):keys i<z:=out.1 i (Nat.zero_le _) lt
  refine ⟨?_,?_⟩
  · by_contra! neg
    exact (before n neg).not_ge stop
  · intro i;constructor
    · exact before i
    · intro lt;by_contra! opposite
      exact lt.not_ge (sharp.trans (order opposite))

theorem integral_cell_interval (keys:ℕ→ℝ) (v:ℤ) (H n:ℕ) (order:Monotone keys) (room:n<2^H)
    (last:(v:ℝ)+1≤keys n) (integral:∀ i:ℕ, i<n → ∃ m:ℤ,keys i=m):
    let a:=lowerPosition keys (v:ℝ) H 0
    let b:=lowerPosition keys ((v:ℝ)+1) H 0
    a≤b ∧ b≤n ∧ ∀ i:ℕ, i<n → (a ≤ i ∧ i<b ↔ keys i=(v:ℝ)):=by
  intro a b
  obtain ⟨an,ac⟩:=lower_position_cut keys (v:ℝ) H n order room (by linarith)
  obtain ⟨bn,bc⟩:=lower_position_cut keys ((v:ℝ)+1) H n order room last
  refine ⟨?_,bn,?_⟩
  · by_contra! lt
    have k:keys b<(v:ℝ):=(ac _).mp lt
    have nlt:¬b<b:=lt_irrefl _
    exact nlt ((bc _).mpr (by linarith))
  · intro i hi;obtain ⟨m,eq⟩:=integral i hi
    constructor
    · rintro ⟨lo,up⟩;have p:(v:ℝ)≤keys i:=by
        by_contra! less
        exact (Nat.not_lt_of_ge lo) ((ac _).mpr less)
      have q:keys i<(v:ℝ)+1:=(bc _).mp up
      rw [eq] at p q ⊢
      have left:v≤m:=by exact_mod_cast p
      have right:m<v+1:=by exact_mod_cast q
      exact_mod_cast (show m=v by omega)
    · intro hit
      constructor
      · by_contra! lower
        exact ((ac _).mp lower).ne hit
      · apply (bc _).mpr;rw [hit];linarith
end NLARootBatch.MomentGeometry
end
