module

public import Mathlib.Data.List.Sort
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

/-! AI mathematical computed-median bounds. Sorting is the actual mergeSort
function; no cost or executed RAM claim is made in this module. -/
noncomputable section
namespace NLACoordinateMedian

theorem sorted_strict_below (L : List ℝ) (hL : L.Pairwise (· ≤ ·))
    (k : ℕ) (hk : k<L.length) :
    (L.filter fun x => decide (x<L[k])).length ≤ k := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a L ih =>
    obtain ⟨ha,hL⟩ := List.pairwise_cons.mp hL
    cases k with
    | zero =>
      have hf : (L.filter fun x => decide (x<a))=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        simpa using not_lt_of_ge (ha x hx)
      simp [hf]
    | succ k =>
      have hk' : k<L.length := by simpa using hk
      have htail := ih hL k hk'
      by_cases h : a<L[k]
      · simpa [h] using Nat.succ_le_succ htail
      · simpa [h] using le_trans htail (Nat.le_succ k)

theorem sorted_strict_above (L : List ℝ) (hL : L.Pairwise (· ≤ ·))
    (k : ℕ) (hk : k<L.length) :
    (L.filter fun x => decide (L[k]<x)).length ≤ L.length-k-1 := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a L ih =>
    obtain ⟨ha,hL⟩ := List.pairwise_cons.mp hL
    cases k with
    | zero =>
      simpa using List.length_filter_le (fun x => decide (a<x)) L
    | succ k =>
      have hk' : k<L.length := by simpa using hk
      have htail := ih hL k hk'
      have h : ¬L[k]<a := not_lt_of_ge (ha L[k] (List.getElem_mem hk'))
      simpa [h] using htail

def median (L : List ℝ) : ℝ :=
  if h : L.length=0 then 0 else
    (L.mergeSort (· ≤ ·))[L.length/2]'(by rw [List.length_mergeSort]; omega)

theorem median_eq_sorted_get (L : List ℝ) (hL : 0<L.length) :
    median L=(L.mergeSort (· ≤ ·))[L.length/2]'(by rw [List.length_mergeSort]; omega) := by
  simp [median,ne_of_gt hL]

theorem median_mem (L : List ℝ) (hL : 0<L.length) : median L∈L := by
  rw [median_eq_sorted_get L hL]
  exact (List.mergeSort_perm L (· ≤ ·)).mem_iff.mp (List.getElem_mem _)

theorem median_strict_below (L : List ℝ) (hL : 0<L.length) :
    (L.filter fun x => decide (x<median L)).length ≤ L.length/2 := by
  let S:=L.mergeSort (· ≤ ·)
  have hs : S.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) L
  have hk : L.length/2<S.length := by simp only [S,List.length_mergeSort]; omega
  have hbound:=sorted_strict_below S hs (L.length/2) hk
  rw [←median_eq_sorted_get L hL] at hbound
  exact ((List.mergeSort_perm L (· ≤ ·)).filter _).length_eq ▸ hbound

theorem median_strict_above (L : List ℝ) (hL : 0<L.length) :
    (L.filter fun x => decide (median L<x)).length ≤ L.length/2 := by
  let S:=L.mergeSort (· ≤ ·)
  have hs : S.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) L
  have hk : L.length/2<S.length := by simp only [S,List.length_mergeSort]; omega
  have hbound:=sorted_strict_above S hs (L.length/2) hk
  rw [←median_eq_sorted_get L hL] at hbound
  have hp:=((List.mergeSort_perm L (· ≤ ·)).filter (fun x=>decide (median L<x))).length_eq
  dsimp [S] at hbound
  simp only [List.length_mergeSort] at hbound
  omega

def centre (L : List ℂ) : ℂ := ⟨median (L.map Complex.re),median (L.map Complex.im)⟩

theorem filter_map_length {α β : Type*} (L : List α) (f : α → β) (p : β → Bool) :
    (L.filter fun x => p (f x)).length=((L.map f).filter p).length := by
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : p (f a)=true <;> simp_all

theorem projection_strict_below {α : Type*} (L : List α) (f : α → ℝ) (hL : 0<L.length) :
    (L.filter fun i => decide (f i<median (L.map f))).length≤L.length/2 := by
  rw [filter_map_length L f (fun x=>decide (x<median (L.map f)))]
  simpa using median_strict_below (L.map f) (by simpa using hL)

theorem projection_strict_above {α : Type*} (L : List α) (f : α → ℝ) (hL : 0<L.length) :
    (L.filter fun i => decide (median (L.map f)<f i)).length≤L.length/2 := by
  rw [filter_map_length L f (fun x=>decide (median (L.map f)<x))]
  simpa using median_strict_above (L.map f) (by simpa using hL)

theorem centre_re_strict_below (L : List ℂ) (hL : 0<L.length) :
    (L.filter fun z => decide (z.re<(centre L).re)).length ≤ L.length/2 := by
  change (L.filter fun z => decide (z.re<median (L.map Complex.re))).length ≤ L.length/2
  rw [filter_map_length L Complex.re (fun x => decide (x<median (L.map Complex.re)))]
  simpa using median_strict_below (L.map Complex.re) (by simpa using hL)

theorem centre_re_strict_above (L : List ℂ) (hL : 0<L.length) :
    (L.filter fun z => decide ((centre L).re<z.re)).length ≤ L.length/2 := by
  change (L.filter fun z => decide (median (L.map Complex.re)<z.re)).length ≤ L.length/2
  rw [filter_map_length L Complex.re (fun x => decide (median (L.map Complex.re)<x))]
  simpa using median_strict_above (L.map Complex.re) (by simpa using hL)

theorem centre_im_strict_below (L : List ℂ) (hL : 0<L.length) :
    (L.filter fun z => decide (z.im<(centre L).im)).length ≤ L.length/2 := by
  change (L.filter fun z => decide (z.im<median (L.map Complex.im))).length ≤ L.length/2
  rw [filter_map_length L Complex.im (fun x => decide (x<median (L.map Complex.im)))]
  simpa using median_strict_below (L.map Complex.im) (by simpa using hL)

theorem centre_im_strict_above (L : List ℂ) (hL : 0<L.length) :
    (L.filter fun z => decide ((centre L).im<z.im)).length ≤ L.length/2 := by
  change (L.filter fun z => decide (median (L.map Complex.im)<z.im)).length ≤ L.length/2
  rw [filter_map_length L Complex.im (fun x => decide (median (L.map Complex.im)<x))]
  simpa using median_strict_above (L.map Complex.im) (by simpa using hL)

theorem centre_norm_le_three (L : List ℂ) (hL : 0<L.length)
    (hNorm : ∀ z∈L, ‖z‖≤2) : ‖centre L‖≤3 := by
  have hr : |(centre L).re|≤2 := by
    obtain ⟨z,hz,he⟩ := List.mem_map.mp (median_mem (L.map Complex.re) (by simpa using hL))
    change |median (L.map Complex.re)|≤2
    rw [←he]
    exact le_trans (Complex.abs_re_le_norm z) (hNorm z hz)
  have hi : |(centre L).im|≤2 := by
    obtain ⟨z,hz,he⟩ := List.mem_map.mp (median_mem (L.map Complex.im) (by simpa using hL))
    change |median (L.map Complex.im)|≤2
    rw [←he]
    exact le_trans (Complex.abs_im_le_norm z) (hNorm z hz)
  have hr2 : (centre L).re^2≤4 := by
    have := (sq_le_sq₀ (abs_nonneg ((centre L).re)) (by norm_num : (0:ℝ)≤2)).mpr hr
    simpa only [sq_abs,show (2:ℝ)^2=4 by norm_num] using this
  have hi2 : (centre L).im^2≤4 := by
    have := (sq_le_sq₀ (abs_nonneg ((centre L).im)) (by norm_num : (0:ℝ)≤2)).mpr hi
    simpa only [sq_abs,show (2:ℝ)^2=4 by norm_num] using this
  have hs:=Complex.sq_norm (centre L)
  rw [Complex.normSq_apply] at hs
  nlinarith [norm_nonneg (centre L)]

end NLACoordinateMedian
end
