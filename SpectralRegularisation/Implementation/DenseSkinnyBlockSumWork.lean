module

public import SpectralRegularisation.Implementation.DenseSkinnyTileInputsWork

@[expose] public section

noncomputable section
namespace NLADenseSkinnyBlockSum
open Matrix NLADenseSkinnyTileInputs

def cellTerm {n w : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin w) ℂ) (i : ℕ) (j : Fin w) (k : ℕ) : ℂ :=
  if h : i < n ∧ k < n then A ⟨i,h.1⟩ ⟨k,h.2⟩*B ⟨k,h.2⟩ j else 0

def cumulative {n w : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin w) ℂ) (row blocks : ℕ) : Matrix (Fin w) (Fin w) ℂ :=
  fun r c => ∑ t ∈ Finset.range blocks, contribution A B row t r c

theorem sum_range_blocks (w blocks : ℕ) (f : ℕ → ℂ) :
    (∑ k ∈ Finset.range (blocks*w), f k) =
      ∑ t ∈ Finset.range blocks, ∑ l ∈ Finset.range w, f (t*w+l) := by
  induction blocks with
  | zero => simp
  | succ blocks ih =>
      rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]

theorem contribution_entry_range {n w : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin w) ℂ) (row inner : ℕ) (r c : Fin w) :
    contribution A B row inner r c =
      ∑ l ∈ Finset.range w, cellTerm A B (row*w+r.val) c (inner*w+l) := by
  rw [Finset.sum_range]
  simp only [contribution,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases hi : row*w+r.val < n <;> by_cases hk : inner*w+l.val < n <;>
    simp [denseTile,skinnyTile,cellTerm,hi,hk]

theorem cumulative_zero {n w : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin w) ℂ) (row : ℕ) : cumulative A B row 0 = 0 := by
  ext r c
  simp [cumulative]

theorem cumulative_succ {n w : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin w) ℂ) (row blocks : ℕ) :
    cumulative A B row (blocks+1) = cumulative A B row blocks+contribution A B row blocks := by
  ext r c
  simp [cumulative,Finset.sum_range_succ,Matrix.add_apply]

theorem cumulative_entry {n w : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin w) ℂ) (row blocks : ℕ) (r c : Fin w) :
    cumulative A B row blocks r c =
      ∑ k ∈ Finset.range (blocks*w), cellTerm A B (row*w+r.val) c k := by
  simp only [cumulative]
  simp_rw [contribution_entry_range]
  exact (sum_range_blocks w blocks (cellTerm A B (row*w+r.val) c)).symm

theorem cellTerm_sum_eq_product {n w : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin w) ℂ) (i limit : ℕ) (j : Fin w) (hLimit : n ≤ limit) :
    (∑ k ∈ Finset.range limit, cellTerm A B i j k) =
      if h : i < n then (A*B) ⟨i,h⟩ j else 0 := by
  by_cases hi : i < n
  · rw [dif_pos hi]
    have hSum : (∑ k ∈ Finset.range n, cellTerm A B i j k) =
        ∑ k ∈ Finset.range limit, cellTerm A B i j k := by
      apply Finset.sum_subset (Finset.range_mono hLimit)
      intro k hk hNot
      have hn : ¬k < n := by simpa only [Finset.mem_range] using hNot
      simp [cellTerm,hn]
    rw [←hSum,Finset.sum_range]
    simp [cellTerm,hi,Matrix.mul_apply]
  · simp [cellTerm,hi]

theorem cumulative_complete {n w : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin w) ℂ) (row blocks : ℕ) (hCover : n ≤ blocks*w) (r c : Fin w) :
    cumulative A B row blocks r c =
      if h : row*w+r.val < n then (A*B) ⟨row*w+r.val,h⟩ c else 0 := by
  rw [cumulative_entry]
  exact cellTerm_sum_eq_product A B (row*w+r.val) (blocks*w) c hCover

end NLADenseSkinnyBlockSum
