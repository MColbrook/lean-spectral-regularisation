module

/- Connect the stored norm-square ratio/exponent to the source hull estimate,
   derive its numerical cap from the actual roots, then reuse the already
   checked field-only endpoint specification. No runtime exp/log/root input. -/
public import SpectralRegularisation.Implementation.ShiftedHullRadiusWork
public import SpectralRegularisation.Implementation.HullEdgeRadiusMachineWork

@[expose] public section

noncomputable section
namespace NLAHullEstimateAnalytic
open Polynomial NLAUpperHullGeometry NLAHullWordStack NLAShiftedHullRadius
open NLAHullIndexShift NLAMahlerTropicalBand NLARootRadiusNumerics
open NLAHullEdgeImplicitRoot NLAHullEdgeRadiusMachine NLARootRadiusEndpoints

theorem estimate_edge_formula (a b : WordVertex) (N : ℕ)
    (ha : 0 < a.2) (hb : 0 < b.2) (hab : a.1 < b.1) (hN : 0 < N) :
    estimate a b N = Real.exp (edgeBreak (toLogVertex a) (toLogVertex b)/(N : ℝ)) := by
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have hDiff : (b.1 : ℝ)-(a.1 : ℝ) ≠ 0 := by
    have h : (a.1 : ℝ) < (b.1 : ℝ) := by exact_mod_cast hab
    linarith
  unfold estimate positiveRoot
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)]
  change Real.exp ((Real.log a.2-Real.log b.2)/((2*(b.1-a.1)*N:ℕ):ℝ)) =
    Real.exp (((Real.log a.2/2-Real.log b.2/2)/((b.1:ℝ)-(a.1:ℝ)))/(N:ℝ))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hab.le]
  congr 1
  field_simp [hNR,hDiff]
  <;> ring

theorem relative_estimate_cap {m : ℕ} (hm : 2 ≤ m) (q r : ℝ)
    (hLower : q/(1+relativeRadiusError m) ≤ r) (hRootCap : r ≤ 17) : q ≤ 64 := by
  have hρ := relative_error_positive_small hm
  have hβ : 0 < 1+relativeRadiusError m := by linarith [hρ.1]
  have hq := (div_le_iff₀ hβ).mp hLower
  have hr := mul_le_mul_of_nonneg_right hRootCap hβ.le
  nlinarith [hρ.2]

theorem computed_shifted_estimate_bounds {n m N : ℕ} (hnm : n ≤ m) (hm : 2 ≤ m)
    (hN : 2^38*m^3 ≤ N) (c : ℂ) (hc : c ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0)
    (hRootOrder : Monotone (fun j => Real.log ‖z j‖)) (hRootCap : ∀ j, ‖z j‖ ≤ 17)
    (k : ℕ) (above : List WordVertex) (b a : WordVertex) (rest : List WordVertex)
    (hHull : (above++b::a::rest).map toLogVertex =
      (NLACoefficientHull.coefficientHull (rootProduct c (fun j => z j^N))).map (shift k))
    (haPos : 0 < a.2) (hbPos : 0 < b.2) (hLower : k ≤ a.1)
    (j : Fin n) (ha : a.1 ≤ k+j.val) (hb : k+j.val < b.1) :
    estimate a b N/(1+relativeRadiusError m) ≤ ‖z j‖ ∧
      ‖z j‖ ≤ estimate a b N*(1+relativeRadiusError m) ∧ estimate a b N ≤ 64 := by
  have hPos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have h := computed_shifted_edge_relative hnm hm hN c hc z hz hRootOrder
    k above b a rest hHull hLower j ha hb
  rw [←estimate_edge_formula a b N haPos hbPos (by omega) hPos] at h
  exact ⟨h.1,h.2,relative_estimate_cap hm _ _ h.1 (hRootCap j)⟩

theorem computed_shifted_endpoints_enclose {n m N : ℕ} (hnm : n ≤ m) (hm : 2 ≤ m)
    (hN : 2^38*m^3 ≤ N) (c : ℂ) (hc : c ≠ 0)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0)
    (hRootOrder : Monotone (fun j => Real.log ‖z j‖)) (hRootCap : ∀ j, ‖z j‖ ≤ 17)
    (k B : ℕ) (above : List WordVertex) (b a : WordVertex) (rest : List WordVertex)
    (hHull : (above++b::a::rest).map toLogVertex =
      (NLACoefficientHull.coefficientHull (rootProduct c (fun j => z j^N))).map (shift k))
    (haPos : 0 < a.2) (hbPos : 0 < b.2) (hLower : k ≤ a.1)
    (j : Fin n) (ha : a.1 ≤ k+j.val) (hb : k+j.val < b.1) :
    (endpoints m B (estimate a b N)).1 ≤ ‖z j‖ ∧
      ‖z j‖ ≤ (endpoints m B (estimate a b N)).2 := by
  obtain ⟨hL,hU,hCap⟩ := computed_shifted_estimate_bounds hnm hm hN c hc z hz hRootOrder hRootCap
    k above b a rest hHull haPos hbPos hLower j ha hb
  exact endpoints_enclose m B hm _ _ (norm_nonneg _) hCap hL hU

end NLAHullEstimateAnalytic
end
