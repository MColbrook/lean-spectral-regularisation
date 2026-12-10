module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdExactLiftWork

@[expose] public section

/-! A computed two-child balanced half-GCD transformation, refined to the
actual Euclidean degree-cut prefix. This is polynomial control, not RAM. -/

noncomputable section
set_option maxRecDepth 16384

namespace NLAPolynomialBalancedHalfGcd

open Polynomial NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdBounds
  NLAPolynomialHalfGcdLift NLAPolynomialHalfGcdLeading
  NLAPolynomialHalfGcdPrefix NLAPolynomialHalfGcdExactLift

variable {K : Type*} [Field K]

theorem partial_constant_pair (f g : K[X]) (hg : g ≠ 0) (hDegree : g.natDegree = 0) :
    partialTransform 0 f g = step (f/g) := by
  classical
  have hRem : f%g = 0 := by
    have h := degree_mod_lt f hg
    rw [degree_eq_natDegree hg,hDegree] at h
    ext i
    simpa using (degree_lt_iff_coeff_zero (f%g) 0).mp h i (Nat.zero_le i)
  rw [partialTransform]
  simp only [hg,false_or,not_lt_zero]
  rw [hRem,partialTransform]
  simp [compose_identity_left]

def balancedTransform (f g : K[X]) (hf : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) :
    {T : Transform K // T = partialTransform ((f.natDegree+1)/2) f g} := by
  classical
  let core : (bound : ℕ) → (f g : K[X]) → (hf : f ≠ 0) →
      (hOrder : g.natDegree ≤ f.natDegree) → f.natDegree ≤ bound →
      {T : Transform K // T = partialTransform ((f.natDegree+1)/2) f g} := fun bound =>
    Nat.strongRecOn bound (fun bound rec f g hf hOrder hLevel => by
      let n := f.natDegree
      let m := (n+1)/2
      by_cases hg : g = 0
      · refine ⟨identity,?_⟩
        symm
        rw [partialTransform]
        simp only [hg,true_or,dite_eq_left]
      by_cases hn : n = 0
      · refine ⟨step (f/g),?_⟩
        have hgn : g.natDegree = 0 := by change g.natDegree ≤ n at hOrder; omega
        have hm : (f.natDegree+1)/2 = 0 := by change (n+1)/2 = 0; omega
        rw [hm]
        exact (partial_constant_pair f g hg hgn).symm
      by_cases hSmall : g.natDegree < m
      · refine ⟨identity,?_⟩
        symm
        rw [partialTransform]
        change (if _ : g = 0 ∨ g.natDegree < m then identity else _) = identity
        simp only [dite_eq_left (Or.inr hSmall)]
      have hm : 0 < m ∧ m ≤ n := by dsimp [m]; omega
      have hnm : n-m < n := by omega
      have hHighF : highPart m f ≠ 0 := highPart_ne_zero m f hf hm.2
      have hHighOrder : (highPart m g).natDegree ≤ (highPart m f).natDegree := by
        simpa only [highPart_natDegree] using Nat.sub_le_sub_right hOrder m
      let r := rec (highPart m f).natDegree
        (by simpa only [highPart_natDegree] using hnm.trans_le hLevel)
        (highPart m f) (highPart m g) hHighF hHighOrder le_rfl
      let R := r.val
      let c := ((n-m)+1)/2
      have hR : R = partialTransform (m+c) f g := by
        calc
          R = partialTransform c (highPart m f) (highPart m g) := by
            simpa only [highPart_natDegree] using r.property
          _ = partialTransform (m+c) f g := computed_partial_high_exact m c f g hOrder
            (by dsimp [c,n]; omega) (by dsimp [c,n]; omega)
      let C := (act R f g).1
      let D := (act R f g).2
      have hPrefix : partialTransform m f g = compose (partialTransform m C D) R := by
        simpa only [←hR] using partialTransform_prefix m (m+c) (by omega) f g
      by_cases hDStop : D = 0 ∨ D.natDegree < m
      · refine ⟨R,?_⟩
        have hId := partialTransform_of_degree_lt m C D ((stop_iff_degree_lt m D).mp hDStop)
        rw [hId,compose_identity_left] at hPrefix
        exact hPrefix.symm
      have hD : D ≠ 0 := by intro h; exact hDStop (Or.inl h)
      have hDLower : m ≤ D.natDegree := by omega
      have hDUpper : D.natDegree < m+c := by
        have h := partialTransform_stops (m+c) f g
        rw [←hR] at h
        exact h.resolve_left hD
      let l := 2*m-D.natDegree
      have hShift : l ≤ D.natDegree := by dsimp [l]; omega
      have hChild : D.natDegree-l ≤ n-m := by dsimp [l,c,m] at *; omega
      have hSecondCut : l+((D.natDegree-l+1)/2) = m := by dsimp [l]; omega
      have hSecondHigh : highPart l D ≠ 0 := highPart_ne_zero l D hD hShift
      have hSecondOrder : (highPart l (C%D)).natDegree ≤ (highPart l D).natDegree := by
        simpa only [highPart_natDegree] using Nat.sub_le_sub_right (remainder_natDegree_le_divisor C D hD) l
      let s := rec (highPart l D).natDegree
        (by simpa only [highPart_natDegree] using (hChild.trans_lt hnm).trans_le hLevel)
        (highPart l D) (highPart l (C%D)) hSecondHigh hSecondOrder le_rfl
      let S := s.val
      have hS : S = partialTransform m D (C%D) := by
        calc
          S = partialTransform ((D.natDegree-l+1)/2) (highPart l D) (highPart l (C%D)) := by
            simpa only [highPart_natDegree] using s.property
          _ = partialTransform (l+((D.natDegree-l+1)/2)) D (C%D) :=
            computed_partial_high_exact l _ D (C%D) (remainder_natDegree_le_divisor C D hD)
              (by omega) (by omega)
          _ = partialTransform m D (C%D) := by rw [hSecondCut]
      refine ⟨compose S (compose (step (C/D)) R),?_⟩
      change compose S (compose (step (C/D)) R) = partialTransform m f g
      rw [hPrefix]
      have hPartial : partialTransform m C D = compose (partialTransform m D (C%D)) (step (C/D)) := by
        rw [partialTransform]
        simp only [dite_eq_right hDStop]
      rw [hPartial,←hS,compose_assoc]
        )
  exact core f.natDegree f g hf hOrder le_rfl

theorem balancedTransform_correct (f g : K[X]) (hf : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) :
    (balancedTransform f g hf hOrder).val = partialTransform ((f.natDegree+1)/2) f g :=
  (balancedTransform f g hf hOrder).property

theorem balancedTransform_stops (f g : K[X]) (hf : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) :
    (act (balancedTransform f g hf hOrder).val f g).2 = 0 ∨
      (act (balancedTransform f g hf hOrder).val f g).2.natDegree < (f.natDegree+1)/2 := by
  rw [balancedTransform_correct]
  exact partialTransform_stops _ f g

theorem balancedTransform_determinant (f g : K[X]) (hf : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) :
    determinant (balancedTransform f g hf hOrder).val = 1 ∨
      determinant (balancedTransform f g hf hOrder).val = -1 := by
  rw [balancedTransform_correct]
  exact partialTransform_determinant _ f g

theorem balancedTransform_common_divisors (f g h : K[X])
    (hf : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) :
    (h ∣ f ∧ h ∣ g) ↔
      (h ∣ (act (balancedTransform f g hf hOrder).val f g).1 ∧
        h ∣ (act (balancedTransform f g hf hOrder).val f g).2) := by
  rw [balancedTransform_correct]
  exact partialTransform_common_divisors _ f g h

theorem balancedTransform_degree_bound (f g : K[X])
    (hf : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) :
    Bounded (f.natDegree-(f.natDegree+1)/2) (balancedTransform f g hf hOrder).val := by
  rw [balancedTransform_correct]
  exact partialTransform_cut_bound _ f g hOrder (by omega)

theorem balancedTransform_first_ne_zero (f g : K[X])
    (hf : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) :
    (act (balancedTransform f g hf hOrder).val f g).1 ≠ 0 := by
  rw [balancedTransform_correct]
  exact partial_first_ne_zero _ f g hf

theorem balancedTransform_first_degrees (f g : K[X])
    (hf : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) :
    (f.natDegree+1)/2 ≤ (act (balancedTransform f g hf hOrder).val f g).1.natDegree ∧
      (act (balancedTransform f g hf hOrder).val f g).1.natDegree ≤ f.natDegree := by
  rw [balancedTransform_correct]
  exact ⟨partial_first_natDegree_ge _ f g (by omega),partial_first_natDegree_le _ f g hOrder⟩

theorem balanced_child_degrees (n d : ℕ) (hn : 0 < n)
    (hLower : (n+1)/2 ≤ d) (hUpper : d < (n+1)/2+((n-(n+1)/2+1)/2)) :
    let m := (n+1)/2
    let l := 2*m-d
    n-m = n/2 ∧ d-l ≤ n/2 ∧ d-l < n ∧ l ≤ d ∧ l+((d-l+1)/2) = m := by
  dsimp
  omega

end NLAPolynomialBalancedHalfGcd

end
