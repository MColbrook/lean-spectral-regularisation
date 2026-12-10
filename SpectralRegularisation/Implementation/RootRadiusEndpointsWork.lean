module

public import SpectralRegularisation.Implementation.RootRadiusGridWork
public import SpectralRegularisation.Implementation.DyadicRootBracketWork

@[expose] public section

noncomputable section

namespace NLARootRadiusEndpoints

open NLARootRadiusNumerics NLAPositiveRootBisection NLADyadicRootBracket NLARootRadiusGrid

/-- Exactly 2^-B/8. The exponent shift is kept visible. -/
def threshold (B : ℕ) : ℝ := (1/2 : ℝ)^(B+3)

def positiveGrid (m B : ℕ) (q : ℝ) : ℝ × ℝ :=
  bisectPoint q (gridDepth m) (coarseBinUpper q (B+3)/2) (coarseBinUpper q (B+3))

/-- These are mathematical endpoint specifications, not root-extraction
    instructions. Executed clients must establish their stored values. -/
def endpoints (m B : ℕ) (q : ℝ) : ℝ × ℝ := by
  classical
  exact if q ≤ threshold B then (0,(1+relativeRadiusError m)*threshold B)
    else ((positiveGrid m B q).1/(1+relativeRadiusError m),
      (positiveGrid m B q).2*(1+relativeRadiusError m))

theorem positiveGrid_spec (m B : ℕ) (hm : 2 ≤ m) (q : ℝ)
    (hThreshold : threshold B < q) (hCap : q ≤ 64) :
    0 < (positiveGrid m B q).1 ∧ (positiveGrid m B q).1 ≤ q ∧
      q ≤ (positiveGrid m B q).2 ∧
      (positiveGrid m B q).2 ≤ (1+relativeRadiusError m/4)*(positiveGrid m B q).1 := by
  have hq : 0 < q := (pow_pos (by norm_num : (0 : ℝ) < 1/2) (B+3)).trans hThreshold
  obtain ⟨j,hj,hL,hU,hUpper⟩ := coarseBin_certificate q (B+3) hThreshold hCap
  have hUPos : 0 < coarseBinUpper q (B+3) := hq.trans_le hU
  have hRange := bisectPoint_range q (gridDepth m) (coarseBinUpper q (B+3)/2)
    (coarseBinUpper q (B+3)) (by linarith)
  have hEnclose := bisectPoint_encloses q (gridDepth m) (coarseBinUpper q (B+3)/2)
    (coarseBinUpper q (B+3)) hL.le hU
  exact ⟨(by change 0 < (bisectPoint _ _ _ _).1; linarith [hRange.1]),
    hEnclose.1,hEnclose.2,grid_bisection_relative_width m hm q _ hUPos.le⟩

theorem endpoints_enclose (m B : ℕ) (hm : 2 ≤ m) (q r : ℝ) (hr : 0 ≤ r)
    (hCap : q ≤ 64) (hLower : q/(1+relativeRadiusError m) ≤ r)
    (hUpper : r ≤ q*(1+relativeRadiusError m)) :
    (endpoints m B q).1 ≤ r ∧ r ≤ (endpoints m B q).2 := by
  have hρ := relative_error_positive_small hm
  have hβ : 0 < 1+relativeRadiusError m := by linarith [hρ.1]
  by_cases h : q ≤ threshold B
  · simp only [endpoints,if_pos h,Prod.fst,Prod.snd]
    refine ⟨hr,?_⟩
    exact hUpper.trans (by nlinarith [mul_le_mul_of_nonneg_right h hβ.le])
  · have hGrid := positiveGrid_spec m B hm q (lt_of_not_ge h) hCap
    simpa only [endpoints,if_neg h,Prod.fst,Prod.snd] using
      enlarge_encloses r q (positiveGrid m B q).1 (positiveGrid m B q).2
        (1+relativeRadiusError m) hβ hGrid.2.1 hGrid.2.2.1 hLower hUpper

theorem positive_endpoints_width (m B : ℕ) (hm : 2 ≤ m) (q : ℝ)
    (hThreshold : threshold B < q) (hCap : q ≤ 64) :
    0 < (endpoints m B q).1 ∧
      (endpoints m B q).2/(endpoints m B q).1 ≤ 1+4*relativeRadiusError m := by
  have hGrid := positiveGrid_spec m B hm q hThreshold hCap
  have hρ := relative_error_positive_small hm
  have hβ : 0 < 1+relativeRadiusError m := by linarith [hρ.1]
  simp only [endpoints,if_neg (not_le.mpr hThreshold),Prod.fst,Prod.snd]
  exact ⟨div_pos hGrid.1 hβ,enlarged_grid_ratio m hm _ _ hGrid.1 hGrid.2.2.2⟩

theorem zero_of_small_true_radius (m B : ℕ) (hm : 2 ≤ m) (q r : ℝ)
    (hLower : q/(1+relativeRadiusError m) ≤ r)
    (hSmall : r < threshold B/(1+relativeRadiusError m)) :
    endpoints m B q = (0,(1+relativeRadiusError m)*threshold B) := by
  have hρ := relative_error_positive_small hm
  have hβ : 0 < 1+relativeRadiusError m := by linarith [hρ.1]
  have hq : q < threshold B := (div_lt_div_iff_of_pos_right hβ).mp (hLower.trans_lt hSmall)
  simp [endpoints,hq.le]

theorem endpoints_monotone (m B : ℕ) (hm : 2 ≤ m) (q s : ℝ) (hqs : q ≤ s) (hCap : s ≤ 64) :
    (endpoints m B q).1 ≤ (endpoints m B s).1 ∧
      (endpoints m B q).2 ≤ (endpoints m B s).2 := by
  have hρ := relative_error_positive_small hm
  have hβ : 0 < 1+relativeRadiusError m := by linarith [hρ.1]
  by_cases hq : q ≤ threshold B
  · by_cases hs : s ≤ threshold B
    · simp [endpoints,hq,hs]
    · have hS := positiveGrid_spec m B hm s (lt_of_not_ge hs) hCap
      simp only [endpoints,if_pos hq,if_neg hs,Prod.fst,Prod.snd]
      refine ⟨(div_pos hS.1 hβ).le,?_⟩
      have hSU : threshold B ≤ (positiveGrid m B s).2 := (lt_of_not_ge hs).le.trans hS.2.2.1
      nlinarith [mul_le_mul_of_nonneg_right hSU hβ.le]
  · have hs : ¬s ≤ threshold B := by intro hs; exact hq (hqs.trans hs)
    have hGrid := common_grid_endpoints_monotone q s (B+3) (gridDepth m) hqs (lt_of_not_ge hq) hCap
    simp only [endpoints,if_neg hq,if_neg hs,Prod.fst,Prod.snd]
    exact ⟨(div_le_div_iff_of_pos_right hβ).mpr hGrid.1,
      mul_le_mul_of_nonneg_right hGrid.2 hβ.le⟩

end NLARootRadiusEndpoints

end
