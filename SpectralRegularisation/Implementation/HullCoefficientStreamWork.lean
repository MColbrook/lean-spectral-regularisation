module

public import SpectralRegularisation.Implementation.HullWordStackWork
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

namespace NLAHullCoefficientStream

open NLAHullWordStack
open scoped Classical

/-- Ordinary interleaved real/imaginary coefficient words. -/
def squareWord (memory : ℕ → ℝ) (base j : ℕ) : ℝ :=
  memory (base+2*j)^2+memory (base+2*j+1)^2

def coefficientVertex (memory : ℕ → ℝ) (base j : ℕ) : WordVertex :=
  (j,squareWord memory base j)

/-- Increasing nonzero coefficient support; the positivity test is exactly
    the ordinary-field branch used by the scan controller. -/
def supportVertices (memory : ℕ → ℝ) (base : ℕ) : ℕ → ℕ → List WordVertex
  | _,0 => []
  | start,count+1 =>
      if 0 < squareWord memory base start then
        coefficientVertex memory base start :: supportVertices memory base (start+1) count
      else supportVertices memory base (start+1) count

theorem squareWord_nonneg (memory : ℕ → ℝ) (base j : ℕ) : 0 ≤ squareWord memory base j := by
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem squareWord_normSq (memory : ℕ → ℝ) (base j : ℕ) :
    squareWord memory base j = Complex.normSq (Complex.mk (memory (base+2*j)) (memory (base+2*j+1))) := by
  simp [squareWord,Complex.normSq_apply,pow_two]

theorem squareWord_eq_zero (memory : ℕ → ℝ) (base j : ℕ) :
    squareWord memory base j = 0 ↔ memory (base+2*j) = 0 ∧ memory (base+2*j+1) = 0 := by
  unfold squareWord
  constructor
  · intro h
    have h1 := sq_nonneg (memory (base+2*j))
    have h2 := sq_nonneg (memory (base+2*j+1))
    constructor <;> nlinarith
  · rintro ⟨h1,h2⟩
    simp [h1,h2]

theorem squareWord_pos_iff (memory : ℕ → ℝ) (base j : ℕ) :
    0 < squareWord memory base j ↔
      Complex.mk (memory (base+2*j)) (memory (base+2*j+1)) ≠ 0 := by
  rw [squareWord_normSq,Complex.normSq_pos]

theorem supportVertices_nil (memory : ℕ → ℝ) (base start : ℕ) :
    supportVertices memory base start 0 = [] := rfl

theorem supportVertices_length (memory : ℕ → ℝ) (base start count : ℕ) :
    (supportVertices memory base start count).length ≤ count := by
  induction count generalizing start with
  | zero => simp [supportVertices]
  | succ count ih =>
    rw [supportVertices]
    split_ifs
    · exact Nat.succ_le_succ (ih (start+1))
    · exact (ih (start+1)).trans (Nat.le_succ _)

theorem supportVertices_positive (memory : ℕ → ℝ) (base start count : ℕ) :
    ∀ v ∈ supportVertices memory base start count, 0 < v.2 := by
  induction count generalizing start with
  | zero => simp [supportVertices]
  | succ count ih =>
    rw [supportVertices]
    split_ifs with h
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact h
      · exact ih (start+1) v hv
    · exact ih (start+1)

theorem supportVertices_bounds (memory : ℕ → ℝ) (base start count : ℕ) :
    ∀ v ∈ supportVertices memory base start count, start ≤ v.1 ∧ v.1 < start+count := by
  induction count generalizing start with
  | zero => simp [supportVertices]
  | succ count ih =>
    rw [supportVertices]
    split_ifs with h
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · simp [coefficientVertex]
      · have hc := ih (start+1) v hv
        omega
    · intro v hv
      have hc := ih (start+1) v hv
      omega

theorem supportVertices_ordered (memory : ℕ → ℝ) (base start count : ℕ) :
    (supportVertices memory base start count).Pairwise (fun a b => a.1 < b.1) := by
  induction count generalizing start with
  | zero => simp [supportVertices]
  | succ count ih =>
    rw [supportVertices]
    split_ifs
    · apply List.pairwise_cons.mpr
      refine ⟨?_,ih (start+1)⟩
      intro v hv
      have hc := supportVertices_bounds memory base (start+1) count v hv
      change start < v.1
      omega
    · exact ih (start+1)

theorem squareWord_congr (left right : ℕ → ℝ) (base j : ℕ)
    (h0 : left (base+2*j) = right (base+2*j))
    (h1 : left (base+2*j+1) = right (base+2*j+1)) :
    squareWord left base j = squareWord right base j := by simp [squareWord,h0,h1]

theorem supportVertices_congr (left right : ℕ → ℝ) (base start count : ℕ)
    (h : ∀ address, base+2*start ≤ address → address < base+2*(start+count) → left address = right address) :
    supportVertices left base start count = supportVertices right base start count := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    have h0 := h (base+2*start) (by omega) (by omega)
    have h1 := h (base+2*start+1) (by omega) (by omega)
    have hSquare := squareWord_congr left right base start h0 h1
    have hVertex : coefficientVertex left base start = coefficientVertex right base start := by
      simp [coefficientVertex,hSquare]
    have hTail := ih (start+1) (by intro address ha hl; apply h address <;> omega)
    simp only [supportVertices,hSquare,hVertex,hTail]

end NLAHullCoefficientStream

end
