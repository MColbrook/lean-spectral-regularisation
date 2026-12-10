module

public import SpectralRegularisation.Implementation.MedianDiskFilterWork
public import SpectralRegularisation.Implementation.DerivativeCommonCentreCanonicalWork
public import Mathlib.Tactic

@[expose] public section

/-! AI common-root instantiation of the computed median filter. Approximation
matching is an explicit source input. One fixed occurrence label is chosen once
and retained by every admissible filtering step, including repeated values. -/
noncomputable section
namespace NLADerivativeMedianFilter
open NLACoordinateMedian NLAMedianDiskFilter NLADerivativeCommonCentreCanonical

theorem common_matched_filter {α : Type*} (F : Polynomial ℂ) (l : ℕ)
    (hHalf : F.natDegree≤2*l) (hlt : l<F.natDegree)
    (values : α → ℂ) (initial : List α) (eta s : ℝ)
    (heta : 0<eta) (hs : 1≤s)
    (hScale : 2*((F.natDegree-l:ℕ):ℝ)+2≤s)
    (hApprox : ∀ z : ℂ, ((Polynomial.derivative)^[l] F).IsRoot z →
      ∃ i∈initial, ‖values i-z‖≤eta/(100*s)) :
    ∃ z : ℂ, ∃ i : α, i∈initial ∧
      ((Polynomial.derivative)^[l] F).IsRoot z ∧ ‖values i-z‖≤eta/(100*s) ∧
      ∀ L : List α, i∈L → ∀ Y : ℂ, ∀ R r0 : ℝ,
        0≤R → l+1≤rootDiskCount F Y R → 50*eta<r0 → s*R≤r0/100 →
        r0/3<‖Y-centre (L.map values)‖ →
        i∈filterDisk values Y (s*R+eta/(100*s)) L ∧
        (filterDisk values Y (s*R+eta/(100*s)) L).length≤L.length/2 := by
  obtain ⟨z,hz,hCommon⟩ := common_derivative_centre F l hHalf hlt
  obtain ⟨i,hi,hMatch⟩ := hApprox z hz
  refine ⟨z,i,hi,hz,hMatch,?_⟩
  intro L hiL Y R r0 hR0 hCount hr0 hR hMove
  have hCapture : ‖z-Y‖≤s*R := le_trans (hCommon Y R hCount)
    (mul_le_mul_of_nonneg_right hScale hR0)
  exact source_filter_step values L i hiL z Y eta s R r0 heta hs hR0 hr0 hR hMove hMatch hCapture

theorem retained_centre_norm_le_three {α : Type*} (values : α → ℂ)
    (initial L : List α) (hL : 0<L.length) (hSub : L⊆initial)
    (hNorm : ∀ i∈initial, ‖values i‖≤2) : ‖centre (L.map values)‖≤3 := by
  apply centre_norm_le_three (L.map values) (by simpa using hL)
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  exact hNorm i (hSub hi)

end NLADerivativeMedianFilter
end
