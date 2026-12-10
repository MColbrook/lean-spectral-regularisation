module

public import SpectralRegularisation.Implementation.FastL1GeometryWork
public import SpectralRegularisation.Implementation.FastL1TopTwoMathWork

@[expose] public section

/-! Pure four-quadrant geometry for the approved physical sweep.
These are mathematical helper results, not a runtime or tree endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1ReflectionMath
open NLAFastL1Geometry

def reflect (negRe negIm : Bool) (z : ℂ) : ℂ :=
  ⟨if negRe then -z.re else z.re,if negIm then -z.im else z.im⟩

def quadrant (n : ℕ) (points : ℕ → ℂ) (i : ℕ) (a b : Bool) : Finset ℕ :=
  (Finset.range n).filter (fun j=>j≠i ∧
    (reflect a b (points i)).re ≤ (reflect a b (points j)).re ∧
    (reflect a b (points i)).im ≤ (reflect a b (points j)).im)

theorem reflect_l1 (a b : Bool) (z : ℂ) : l1 (reflect a b z)=l1 z := by
  cases a <;> cases b <;> simp [reflect,l1]

theorem reflect_sub (a b : Bool) (p q : ℂ) :
    reflect a b (p-q)=reflect a b p-reflect a b q := by
  cases a <;> cases b <;> apply Complex.ext <;> simp [reflect] <;> ring

theorem reflect_distance (a b : Bool) (p q : ℂ) :
    l1 (reflect a b p-reflect a b q)=l1 (p-q) := by
  rw [←reflect_sub,reflect_l1]

theorem quadrants_cover (p q : ℂ) :
    ∃ a b : Bool,(reflect a b q).re ≤ (reflect a b p).re ∧
      (reflect a b q).im ≤ (reflect a b p).im := by
  by_cases hr : q.re ≤ p.re
  · by_cases hi : q.im ≤ p.im
    · exact ⟨false,false,hr,hi⟩
    · exact ⟨false,true,hr,by simpa [reflect] using neg_le_neg (le_of_not_ge hi)⟩
  · by_cases hi : q.im ≤ p.im
    · exact ⟨true,false,by simpa [reflect] using neg_le_neg (le_of_not_ge hr),hi⟩
    · exact ⟨true,true,by simpa [reflect] using neg_le_neg (le_of_not_ge hr),
        by simpa [reflect] using neg_le_neg (le_of_not_ge hi)⟩

theorem dominance_distance (a b : Bool) (p q : ℂ)
    (hr : (reflect a b q).re ≤ (reflect a b p).re)
    (hi : (reflect a b q).im ≤ (reflect a b p).im) :
    l1 (p-q)=((reflect a b p).re+(reflect a b p).im)-
      ((reflect a b q).re+(reflect a b q).im) := by
  rw [←reflect_distance a b p q]
  simp only [l1,Complex.sub_re,Complex.sub_im,abs_of_nonneg (sub_nonneg.mpr hr),
    abs_of_nonneg (sub_nonneg.mpr hi)]
  ring

theorem mem_quadrant (n : ℕ) (points : ℕ → ℂ) (i j : ℕ) (a b : Bool) :
    j∈quadrant n points i a b ↔ j<n ∧ j≠i ∧
      (reflect a b (points i)).re ≤ (reflect a b (points j)).re ∧
      (reflect a b (points i)).im ≤ (reflect a b (points j)).im := by
  simp [quadrant]

theorem point_in_some_quadrant (n : ℕ) (points : ℕ → ℂ) (i j : ℕ)
    (hj : j<n) (hne : j≠i) : ∃ a b : Bool,j∈quadrant n points i a b := by
  obtain ⟨a,b,hr,hi⟩:=quadrants_cover (points j) (points i)
  exact ⟨a,b,(mem_quadrant n points i j a b).mpr ⟨hj,hne,hr,hi⟩⟩

theorem quadrant_minimum_distance (n : ℕ) (points : ℕ → ℂ) (i j k : ℕ) (a b : Bool)
    (hMin : NLAFastL1TopTwo.Minimum
      (fun t=>(reflect a b (points t)).re+(reflect a b (points t)).im)
      (quadrant n points i a b) (some j)) (hk : k∈quadrant n points i a b) :
    j<n ∧ j≠i ∧ l1 (points j-points i) ≤ l1 (points k-points i) := by
  have hm : j∈quadrant n points i a b ∧
      ∀ t∈quadrant n points i a b,(reflect a b (points j)).re+(reflect a b (points j)).im ≤
        (reflect a b (points t)).re+(reflect a b (points t)).im := hMin
  have hj:=(mem_quadrant n points i j a b).mp hm.1
  have hk':=(mem_quadrant n points i k a b).mp hk
  refine ⟨hj.1,hj.2.1,?_⟩
  rw [dominance_distance a b (points j) (points i) hj.2.2.1 hj.2.2.2,
    dominance_distance a b (points k) (points i) hk'.2.2.1 hk'.2.2.2]
  exact sub_le_sub_right (hm.2 k hk) _

end NLAFastL1ReflectionMath
end
