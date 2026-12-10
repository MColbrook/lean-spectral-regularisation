module

public import SpectralRegularisation.Implementation.PolynomialBalancedHalfGcdWork
public import SpectralRegularisation.Implementation.PolynomialResultantLiftWork

@[expose] public section

/-! Balanced computation of normalized resultant-prefix weights. Polynomial
operations are mathematical computations; instruction refinement is separate. -/

noncomputable section
set_option maxRecDepth 16384

namespace NLAPolynomialBalancedResultant

open Polynomial NLAPolynomialResultantEuclid NLAPolynomialHalfGcdAlgebra
  NLAPolynomialHalfGcdBounds NLAPolynomialHalfGcdLift NLAPolynomialHalfGcdLeading
  NLAPolynomialHalfGcdPrefix NLAPolynomialHalfGcdExactLift NLAPolynomialBalancedHalfGcd
  NLAPolynomialResultantPrefix NLAPolynomialResultantLift

variable {K : Type*} [Field K]

def liftFactor (k : ℕ) (a b : K[X]) (T : Transform K) : K :=
  (-1)^(k*(a.natDegree+(act T a b).1.natDegree))*
    (determinant T).coeff 0^(k*k)*((act T a b).1.leadingCoeff/a.leadingCoeff)^k

theorem constant_remainder_zero (f g : K[X]) (hg : g ≠ 0) (hDegree : g.natDegree = 0) :
    f%g = 0 := by
  have h := degree_mod_lt f hg
  rw [degree_eq_natDegree hg,hDegree] at h
  ext i
  simpa using (degree_lt_iff_coeff_zero (f%g) 0).mp h i (Nat.zero_le i)

theorem constant_prefixWeight (f g : K[X]) (hF : f.natDegree = 0) (hG : g.natDegree = 0) :
    prefixWeight 0 f g = 1 := by
  classical
  by_cases hg : g = 0
  · rw [prefixWeight]
    simp [hg]
  rw [prefixWeight]
  simp only [hF,hG,Nat.zero_mul,pow_zero,one_mul,div_one]
  rw [constant_remainder_zero f g hg hG,prefixWeight]
  simp

def balancedWeight (f g : K[X]) (hf : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) :
    {v : K // v = prefixWeight ((f.natDegree+1)/2) f g} := by
  classical
  let core : (bound : ℕ) → (f g : K[X]) → (hf : f ≠ 0) →
      (hOrder : g.natDegree ≤ f.natDegree) → f.natDegree ≤ bound →
      {v : K // v = prefixWeight ((f.natDegree+1)/2) f g} := fun bound =>
    Nat.strongRecOn bound (fun bound rec f g hf hOrder hLevel => by
      let n := f.natDegree
      let m := (n+1)/2
      by_cases hg : g = 0
      · refine ⟨1,?_⟩
        exact (prefixWeight_of_degree_lt _ f g ((stop_iff_degree_lt _ g).mp (Or.inl hg))).symm
      by_cases hn : n = 0
      · refine ⟨1,?_⟩
        have hgn : g.natDegree = 0 := by change g.natDegree ≤ n at hOrder; omega
        have hm : (f.natDegree+1)/2 = 0 := by change (n+1)/2 = 0; omega
        rw [hm]
        exact (constant_prefixWeight f g hn hgn).symm
      by_cases hSmall : g.natDegree < m
      · refine ⟨1,?_⟩
        exact (prefixWeight_of_degree_lt m f g ((stop_iff_degree_lt m g).mp (Or.inr hSmall))).symm
      have hm : 0 < m ∧ m ≤ n := by dsimp [m]; omega
      have hnm : n-m < n := by omega
      have hHighF : highPart m f ≠ 0 := highPart_ne_zero m f hf hm.2
      have hHighOrder : (highPart m g).natDegree ≤ (highPart m f).natDegree := by
        simpa only [highPart_natDegree] using Nat.sub_le_sub_right hOrder m
      let r := balancedTransform (highPart m f) (highPart m g) hHighF hHighOrder
      let w1 := rec (highPart m f).natDegree
        (by simpa only [highPart_natDegree] using hnm.trans_le hLevel)
        (highPart m f) (highPart m g) hHighF hHighOrder le_rfl
      let R := r.val
      let c := ((n-m)+1)/2
      have hRH : R = partialTransform c (highPart m f) (highPart m g) := by
        simpa only [highPart_natDegree] using r.property
      have hw1 : w1.val = prefixWeight c (highPart m f) (highPart m g) := by
        simpa only [highPart_natDegree] using w1.property
      have hR : R = partialTransform (m+c) f g := hRH.trans
        (computed_partial_high_exact m c f g hOrder (by dsimp [c,n]; omega) (by dsimp [c,n]; omega))
      let rho := liftFactor m (highPart m f) (highPart m g) R*w1.val
      have hRho : rho = prefixWeight (m+c) f g := by
        simpa only [rho,liftFactor,←hRH,←hw1] using
          (computed_prefixWeight_high_lift m c f g hf hm.2 hOrder
            (by dsimp [c,n]; omega) (by dsimp [c,n]; omega)).symm
      let C := (act R f g).1
      let D := (act R f g).2
      have hPrefix : prefixWeight m f g = prefixWeight (m+c) f g*prefixWeight m C D := by
        simpa only [←hR] using prefixWeight_composition m (m+c) (by omega) f g
      by_cases hDStop : D = 0 ∨ D.natDegree < m
      · refine ⟨rho,?_⟩
        rw [prefixWeight_of_degree_lt m C D ((stop_iff_degree_lt m D).mp hDStop),mul_one] at hPrefix
        exact hRho.trans hPrefix.symm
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
      let s := balancedTransform (highPart l D) (highPart l (C%D)) hSecondHigh hSecondOrder
      let w2 := rec (highPart l D).natDegree
        (by simpa only [highPart_natDegree] using (hChild.trans_lt hnm).trans_le hLevel)
        (highPart l D) (highPart l (C%D)) hSecondHigh hSecondOrder le_rfl
      let S := s.val
      have hSH : S = partialTransform ((D.natDegree-l+1)/2) (highPart l D) (highPart l (C%D)) := by
        simpa only [highPart_natDegree] using s.property
      have hw2 : w2.val = prefixWeight ((D.natDegree-l+1)/2) (highPart l D) (highPart l (C%D)) := by
        simpa only [highPart_natDegree] using w2.property
      let sigma := liftFactor l (highPart l D) (highPart l (C%D)) S*w2.val
      have hSigma : sigma = prefixWeight m D (C%D) := by
        have h := computed_prefixWeight_high_lift l ((D.natDegree-l+1)/2) D (C%D)
          hD hShift (remainder_natDegree_le_divisor C D hD) (by omega) (by omega)
        rw [hSecondCut] at h
        simpa only [sigma,liftFactor,←hSH,←hw2] using h.symm
      refine ⟨rho*(((-1)^(C.natDegree*D.natDegree)*D.leadingCoeff^C.natDegree/C.leadingCoeff^D.natDegree)*sigma),?_⟩
      have hW : prefixWeight m C D =
          ((-1)^(C.natDegree*D.natDegree)*D.leadingCoeff^C.natDegree/C.leadingCoeff^D.natDegree)*
            prefixWeight m D (C%D) := by rw [prefixWeight]; exact dite_eq_right hDStop
      rw [hW,←hRho,←hSigma] at hPrefix
      exact hPrefix.symm
    )
  exact core f.natDegree f g hf hOrder le_rfl

theorem balancedWeight_correct (f g : K[X]) (hf : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) :
    (balancedWeight f g hf hOrder).val = prefixWeight ((f.natDegree+1)/2) f g :=
  (balancedWeight f g hf hOrder).property

theorem constant_pair_resultant (f g : K[X]) (hF : f.natDegree = 0) (hG : g.natDegree = 0) :
    standardResultant f g = 1 := by
  rw [constant_of_natDegree_zero g hG,standardResultant_C_right,hF]
  simp

def balancedResultant (f g : K[X]) (hf : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) :
    {v : K // v = standardResultant f g} := by
  classical
  let core : (bound : ℕ) → (f g : K[X]) → (hf : f ≠ 0) →
      (hOrder : g.natDegree ≤ f.natDegree) → f.natDegree ≤ bound →
      {v : K // v = standardResultant f g} := fun bound =>
    Nat.strongRecOn bound (fun bound rec f g hf hOrder hLevel => by
      let n := f.natDegree
      let m := (n+1)/2
      by_cases hn : n = 0
      · refine ⟨1,?_⟩
        exact (constant_pair_resultant f g hn (by change g.natDegree ≤ n at hOrder; omega)).symm
      have hm : 0 < m ∧ m ≤ n := by dsimp [m]; omega
      let T := (balancedTransform f g hf hOrder).val
      let w := (balancedWeight f g hf hOrder).val
      let C := (act T f g).1
      let D := (act T f g).2
      have hT : T = partialTransform m f g := balancedTransform_correct f g hf hOrder
      have hW : w = prefixWeight m f g := balancedWeight_correct f g hf hOrder
      have hC : C ≠ 0 := by
        exact balancedTransform_first_ne_zero f g hf hOrder
      have hCdegree : m ≤ C.natDegree := (balancedTransform_first_degrees f g hf hOrder).1
      have hFormula : standardResultant f g = w*f.leadingCoeff^g.natDegree/C.leadingCoeff^D.natDegree*
          standardResultant C D := by
        simpa only [←hT,←hW] using resultant_prefix_quotient m f g hf
      by_cases hD : D = 0
      · refine ⟨0,?_⟩
        have hPositive : 0 < C.natDegree := by omega
        rw [hD,standardResultant_zero_right,zero_pow (by omega),mul_zero] at hFormula
        exact hFormula.symm
      have hDdegree : D.natDegree < m :=
        (balancedTransform_stops f g hf hOrder).resolve_left hD
      have hChild : D.natDegree < n := by omega
      let result := rec D.natDegree (hChild.trans_le hLevel) D (C%D) hD
        (remainder_natDegree_le_divisor C D hD) le_rfl
      refine ⟨w*f.leadingCoeff^g.natDegree/C.leadingCoeff^D.natDegree*
        ((-1)^(C.natDegree*D.natDegree)*D.leadingCoeff^(C.natDegree-(C%D).natDegree)*result.val),?_⟩
      rw [result.property]
      exact (hFormula.trans (congrArg (w*f.leadingCoeff^g.natDegree/C.leadingCoeff^D.natDegree*·)
        (standardResultant_euclidean_step C D hD))).symm
    )
  exact core f.natDegree f g hf hOrder le_rfl

theorem balancedResultant_correct (f g : K[X]) (hf : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree) :
    (balancedResultant f g hf hOrder).val = standardResultant f g :=
  (balancedResultant f g hf hOrder).property

def computedResultant (f g : K[X]) : {v : K // v = standardResultant f g} := by
  classical
  by_cases hf : f = 0
  · refine ⟨(0:K)^g.natDegree,?_⟩
    rw [hf,standardResultant_comm,standardResultant_zero_right]
    simp
  by_cases hOrder : g.natDegree ≤ f.natDegree
  · exact balancedResultant f g hf hOrder
  have hg : g ≠ 0 := by
    intro hg
    simp only [hg,natDegree_zero,Nat.zero_le] at hOrder
    exact hOrder trivial
  let swapped := balancedResultant g f hg (by omega)
  refine ⟨(-1)^(f.natDegree*g.natDegree)*swapped.val,?_⟩
  rw [swapped.property]
  exact (standardResultant_comm f g).symm

theorem computedResultant_correct (f g : K[X]) :
    (computedResultant f g).val = standardResultant f g := (computedResultant f g).property

end NLAPolynomialBalancedResultant

end
