module

public import SpectralRegularisation.Implementation.CoordinateMedianWork
public import Mathlib.Tactic

@[expose] public section

/-! AI mathematical label-preserving disk filter. Membership uses only a
squared-distance comparison. An actual RAM implementation/cost is separate. -/
noncomputable section
namespace NLAMedianDiskFilter
open NLACoordinateMedian

theorem inflated_radius_small (eta s R r0 : ℝ) (heta : 0<eta) (hs : 1≤s)
    (hr0 : 50*eta<r0) (hR : s*R≤r0/100) :
    s*R+eta/(100*s)<r0/50 := by
  have hs0 : 0<s := by linarith
  have hr00 : 0<r0 := by linarith
  have ha : eta/(100*s)<r0/100 := by
    apply (div_lt_iff₀ (by positivity : 0<100*s)).mpr
    nlinarith
  linarith

theorem displaced_coordinate (C Y : ℂ) (r0 t : ℝ) (hr0 : 0<r0)
    (ht : t<r0/50) (hMove : r0/3<‖Y-C‖) :
    C.re+t<Y.re ∨ Y.re+t<C.re ∨ C.im+t<Y.im ∨ Y.im+t<C.im := by
  by_contra h
  push Not at h
  have hr : |(Y-C).re|≤t := by
    rw [Complex.sub_re,abs_le]
    constructor <;> linarith
  have hi : |(Y-C).im|≤t := by
    rw [Complex.sub_im,abs_le]
    constructor <;> linarith
  have hn:=Complex.norm_le_abs_re_add_abs_im (Y-C)
  linarith

theorem disk_strict_side (C Y : ℂ) (r0 t : ℝ) (hr0 : 0<r0)
    (ht : t<r0/50) (hMove : r0/3<‖Y-C‖) :
    (∀ z, ‖z-Y‖≤t → C.re<z.re) ∨
    (∀ z, ‖z-Y‖≤t → z.re<C.re) ∨
    (∀ z, ‖z-Y‖≤t → C.im<z.im) ∨
    (∀ z, ‖z-Y‖≤t → z.im<C.im) := by
  rcases displaced_coordinate C Y r0 t hr0 ht hMove with h|h|h|h
  · left; intro z hz
    have hc:=abs_le.mp (le_trans (Complex.abs_re_le_norm (z-Y)) hz)
    simp only [Complex.sub_re] at hc
    linarith
  · right; left; intro z hz
    have hc:=abs_le.mp (le_trans (Complex.abs_re_le_norm (z-Y)) hz)
    simp only [Complex.sub_re] at hc
    linarith
  · right; right; left; intro z hz
    have hc:=abs_le.mp (le_trans (Complex.abs_im_le_norm (z-Y)) hz)
    simp only [Complex.sub_im] at hc
    linarith
  · right; right; right; intro z hz
    have hc:=abs_le.mp (le_trans (Complex.abs_im_le_norm (z-Y)) hz)
    simp only [Complex.sub_im] at hc
    linarith

def filterDisk {α : Type*} (values : α → ℂ) (Y : ℂ) (t : ℝ) (L : List α) : List α :=
  L.filter fun i => decide (Complex.normSq (values i-Y)≤t*t)

theorem normSq_le_iff (z : ℂ) (t : ℝ) (ht : 0≤t) :
    Complex.normSq z≤t*t ↔ ‖z‖≤t := by
  have h:=Complex.sq_norm z
  constructor <;> intro hz <;> nlinarith [norm_nonneg z]

theorem mem_filterDisk {α : Type*} (values : α → ℂ) (Y : ℂ) (t : ℝ)
    (ht : 0≤t) (L : List α) (i : α) :
    i∈filterDisk values Y t L ↔ i∈L ∧ ‖values i-Y‖≤t := by
  simp [filterDisk,normSq_le_iff (values i-Y) t ht]

theorem same_match_retained {α : Type*} (values : α → ℂ) (L : List α) (i : α)
    (hi : i∈L) (z Y : ℂ) (a t : ℝ) (ht : 0≤t)
    (hMatch : ‖values i-z‖≤a) (hCapture : ‖z-Y‖+a≤t) :
    i∈filterDisk values Y t L := by
  apply (mem_filterDisk values Y t ht L i).mpr
  refine ⟨hi,?_⟩
  have hn : ‖values i-Y‖≤‖values i-z‖+‖z-Y‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (values i-z) (z-Y)
  linarith

theorem filter_length_mono {α : Type*} (L : List α) (p q : α → Bool)
    (h : ∀ i∈L, p i=true → q i=true) : (L.filter p).length≤(L.filter q).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ht:=ih (by intro i hi; exact h i (by simp [hi]))
    have ha:=h a (by simp)
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

theorem filter_at_median_halves {α : Type*} (values : α → ℂ) (L : List α)
    (hL : 0<L.length) (Y : ℂ) (r0 t : ℝ) (hr0 : 0<r0) (ht0 : 0≤t)
    (ht : t<r0/50) (hMove : r0/3<‖Y-centre (L.map values)‖) :
    (filterDisk values Y t L).length≤L.length/2 := by
  let C:=centre (L.map values)
  have hmem (i : α) (hi : decide (Complex.normSq (values i-Y)≤t*t)=true) :
      ‖values i-Y‖≤t := (normSq_le_iff (values i-Y) t ht0).mp (of_decide_eq_true hi)
  have hrelo : (L.filter fun i=>decide ((values i).re<C.re)).length≤L.length/2 := by
    simpa [C,centre,List.map_map,Function.comp_def] using projection_strict_below L (fun i=>(values i).re) hL
  have hrehi : (L.filter fun i=>decide (C.re<(values i).re)).length≤L.length/2 := by
    simpa [C,centre,List.map_map,Function.comp_def] using projection_strict_above L (fun i=>(values i).re) hL
  have himlo : (L.filter fun i=>decide ((values i).im<C.im)).length≤L.length/2 := by
    simpa [C,centre,List.map_map,Function.comp_def] using projection_strict_below L (fun i=>(values i).im) hL
  have himhi : (L.filter fun i=>decide (C.im<(values i).im)).length≤L.length/2 := by
    simpa [C,centre,List.map_map,Function.comp_def] using projection_strict_above L (fun i=>(values i).im) hL
  rcases disk_strict_side C Y r0 t hr0 ht hMove with h|h|h|h
  · exact le_trans (filter_length_mono L _ _ (by intro i _ hi; exact decide_eq_true (h (values i) (hmem i hi)))) hrehi
  · exact le_trans (filter_length_mono L _ _ (by intro i _ hi; exact decide_eq_true (h (values i) (hmem i hi)))) hrelo
  · exact le_trans (filter_length_mono L _ _ (by intro i _ hi; exact decide_eq_true (h (values i) (hmem i hi)))) himhi
  · exact le_trans (filter_length_mono L _ _ (by intro i _ hi; exact decide_eq_true (h (values i) (hmem i hi)))) himlo

theorem source_filter_step {α : Type*} (values : α → ℂ) (L : List α) (i : α)
    (hi : i∈L) (z Y : ℂ) (eta s R r0 : ℝ) (heta : 0<eta) (hs : 1≤s)
    (hR0 : 0≤R) (hr0 : 50*eta<r0) (hR : s*R≤r0/100)
    (hMove : r0/3<‖Y-centre (L.map values)‖)
    (hMatch : ‖values i-z‖≤eta/(100*s)) (hCapture : ‖z-Y‖≤s*R) :
    i∈filterDisk values Y (s*R+eta/(100*s)) L ∧
    (filterDisk values Y (s*R+eta/(100*s)) L).length≤L.length/2 := by
  have hs0 : 0<s := by linarith
  have ht0 : 0≤s*R+eta/(100*s) := by positivity
  refine ⟨same_match_retained values L i hi z Y _ _ ht0 hMatch (by linarith),?_⟩
  have hL : 0<L.length := List.length_pos_of_mem hi
  exact filter_at_median_halves values L hL Y r0 _ (by linarith) ht0
    (inflated_radius_small eta s R r0 heta hs hr0 hR) hMove

end NLAMedianDiskFilter
end
