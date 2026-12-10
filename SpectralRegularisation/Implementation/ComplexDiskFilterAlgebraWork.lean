module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Tactic

@[expose] public section

/-! AI stable finite-prefix filter specification; no supplied mask or result. -/
noncomputable section
namespace NLAComplexDiskFilterAlgebra

def retained (value : ℕ → ℂ) (Y : ℂ) (t : ℝ) : ℕ → List ℂ
  | 0 => []
  | n+1 => if Complex.normSq (value n-Y)≤t*t then retained value Y t n++[value n]
      else retained value Y t n

theorem retained_length_le (value : ℕ → ℂ) (Y : ℂ) (t : ℝ) (n : ℕ) :
    (retained value Y t n).length≤n := by
  induction n with
  | zero => simp [retained]
  | succ n ih =>
    dsimp only [retained]
    split_ifs
    · simp only [List.length_append,List.length_singleton]; omega
    · omega

theorem retained_eq_filter (value : ℕ → ℂ) (Y : ℂ) (t : ℝ) (n : ℕ) :
    retained value Y t n=((List.range n).map value).filter
      (fun z=>decide (Complex.normSq (z-Y)≤t*t)) := by
  induction n with
  | zero => simp [retained]
  | succ n ih =>
    by_cases h : Complex.normSq (value n-Y)≤t*t
    all_goals simp [retained,List.range_succ,List.map_append,List.filter_append,ih,h]

theorem retained_eq_labels (value : ℕ → ℂ) (Y : ℂ) (t : ℝ) (n : ℕ) :
    retained value Y t n=((List.range n).filter
      (fun i=>decide (Complex.normSq (value i-Y)≤t*t))).map value := by
  induction n with
  | zero => simp [retained]
  | succ n ih =>
    by_cases h : Complex.normSq (value n-Y)≤t*t
    all_goals simp [retained,List.range_succ,List.map_append,List.filter_append,ih,h]

theorem retained_mem_inside (value : ℕ → ℂ) (Y : ℂ) (t : ℝ) (n : ℕ) (z : ℂ)
    (hz : z∈retained value Y t n) : Complex.normSq (z-Y)≤t*t := by
  rw [retained_eq_filter] at hz
  exact of_decide_eq_true (List.mem_filter.mp hz).2

end NLAComplexDiskFilterAlgebra
end
