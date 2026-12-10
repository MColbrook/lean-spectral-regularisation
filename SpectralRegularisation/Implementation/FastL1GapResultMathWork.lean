module

public import SpectralRegularisation.Implementation.FastL1SweepCandidatesWork
public import SpectralRegularisation.Implementation.FastL1GapMathWork

@[expose] public section

/-! Four exact sweep results give the full intended nearest-l1 gap in the original labels.
-/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1GapResultMath
open NLAFastL1Nearest NLAFastL1GeneratedPointMath NLAFastL1SweepCandidates
  NLAFastL1SweepOutputMath NLAFastL1ReflectionMath NLAPolynomialDegree

theorem gap_eq_of_minimum (n : ℕ) (hn : 2 ≤ n) (original : ℕ → ℝ) (source q : ℕ)
    (hq : q<n) (value : ℝ)
    (hAttained : ∃ j,j<n ∧ j≠q ∧ value=distance original source q j)
    (hUpper : ∀ j,j<n → j≠q → value ≤ distance original source q j) :
    value=gap n original source q := by
  obtain ⟨hNonneg,hGapAttained,hGapUpper⟩:=gap_attained n hn original source q hq
  apply le_antisymm
  · obtain ⟨j,hj,hNe,hGap⟩:=hGapAttained
    rw [hGap]
    exact hUpper j hj hNe
  · obtain ⟨j,hj,hNe,hValue⟩:=hAttained
    rw [hValue]
    exact hGapUpper j hj hNe

theorem four_sweeps_exact (n : ℕ) (hn : 2 ≤ n) (source : ℕ) (original : ℕ → ℝ)
    (v0 v1 v2 v3 v4 : ℕ → ℝ)
    (hInitial : ∀ q,q<n → ∃ j,j<n ∧ j≠q ∧ v0 q=distance original source q j)
    (h00 : ∀ q,q<n → Result (score original source (reflectionSign false) (reflectionSign false)) v0
      (candidates n source original (reflectionSign false) (reflectionSign false)) q (v1 q))
    (h10 : ∀ q,q<n → Result (score original source (reflectionSign true) (reflectionSign false)) v1
      (candidates n source original (reflectionSign true) (reflectionSign false)) q (v2 q))
    (h01 : ∀ q,q<n → Result (score original source (reflectionSign false) (reflectionSign true)) v2
      (candidates n source original (reflectionSign false) (reflectionSign true)) q (v3 q))
    (h11 : ∀ q,q<n → Result (score original source (reflectionSign true) (reflectionSign true)) v3
      (candidates n source original (reflectionSign true) (reflectionSign true)) q (v4 q)) :
    ∀ q,q<n → v4 q=gap n original source q := by
  intro q hq
  obtain ⟨hA1,hM1,hQ00⟩:=result_reflected n source q original false false v0 (v1 q) (hInitial q hq) (h00 q hq)
  obtain ⟨hA2,hM2,hQ10⟩:=result_reflected n source q original true false v1 (v2 q) hA1 (h10 q hq)
  obtain ⟨hA3,hM3,hQ01⟩:=result_reflected n source q original false true v2 (v3 q) hA2 (h01 q hq)
  obtain ⟨hA4,hM4,hQ11⟩:=result_reflected n source q original true true v3 (v4 q) hA3 (h11 q hq)
  apply gap_eq_of_minimum n hn original source q hq (v4 q) hA4
  intro j hj hNe
  obtain ⟨a,b,hQuadrant⟩:=point_in_some_quadrant n (fun t=>readComplex original source t) q j hj hNe
  cases a <;> cases b
  · exact hM4.trans (hM3.trans (hM2.trans (hQ00 j hQuadrant)))
  · exact hM4.trans (hQ01 j hQuadrant)
  · exact hM4.trans (hM3.trans (hQ10 j hQuadrant))
  · exact hQ11 j hQuadrant

end NLAFastL1GapResultMath
end
