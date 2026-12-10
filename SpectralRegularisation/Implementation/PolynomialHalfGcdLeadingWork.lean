module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdBoundsWork

@[expose] public section

/-! Leading-degree stability of lifted high-part transformations. This
supplies a genuine noncancellation fact for balanced half-GCD recursion;
it neither assumes nor implements a fast recursive controller. -/

noncomputable section

namespace NLAPolynomialHalfGcdLeading

open Polynomial NLANewtonReciprocal NLAPolynomialHalfGcdAlgebra
  NLAPolynomialHalfGcdLift NLAPolynomialHalfGcdBounds

variable {K : Type*} [Field K]

theorem product_degree_lt_of_le_lt (d k : ℕ) (f g : K[X])
    (hf : f.degree ≤ (d : WithBot ℕ)) (hg : g.degree < (k : WithBot ℕ)) :
    (f*g).degree < ((d+k : ℕ) : WithBot ℕ) := by
  by_cases hf0 : f = 0
  · simp [hf0]
  by_cases hg0 : g = 0
  · simp [hg0]
  rw [degree_eq_natDegree hf0] at hf
  rw [degree_eq_natDegree hg0] at hg
  have hfn : f.natDegree ≤ d := by exact_mod_cast hf
  have hgn : g.natDegree < k := by exact_mod_cast hg
  rw [degree_eq_natDegree (mul_ne_zero hf0 hg0),natDegree_mul hf0 hg0]
  exact_mod_cast (show f.natDegree+g.natDegree < d+k by omega)

theorem row_low_error_bounded (k d : ℕ) (u v f g : K[X])
    (hu : u.degree ≤ (d : WithBot ℕ)) (hv : v.degree ≤ (d : WithBot ℕ)) :
    (u*truncate k f+v*truncate k g).degree < ((k+d : ℕ) : WithBot ℕ) := by
  apply sum_degree_lt_count
  · simpa only [Nat.add_comm d k] using product_degree_lt_of_le_lt d k u (truncate k f) hu (truncate_degree k f)
  · simpa only [Nat.add_comm d k] using product_degree_lt_of_le_lt d k v (truncate k g) hv (truncate_degree k g)

theorem row_leading_stable (k d : ℕ) (u v f g : K[X])
    (hu : u.degree ≤ (d : WithBot ℕ)) (hv : v.degree ≤ (d : WithBot ℕ))
    (hH : u*highPart k f+v*highPart k g ≠ 0)
    (hGap : d ≤ (u*highPart k f+v*highPart k g).natDegree) :
    (u*f+v*g).natDegree = k+(u*highPart k f+v*highPart k g).natDegree ∧
      (u*f+v*g).leadingCoeff = (u*highPart k f+v*highPart k g).leadingCoeff ∧
      u*f+v*g ≠ 0 := by
  let H := u*highPart k f+v*highPart k g
  let E := u*truncate k f+v*truncate k g
  have hShiftDegree : (X^k*H).degree = ((k+H.natDegree : ℕ) : WithBot ℕ) := by
    rw [degree_mul,degree_X_pow,degree_eq_natDegree hH]
    norm_cast
  have hShiftNatDegree : (X^k*H).natDegree = k+H.natDegree := by
    rw [natDegree_mul (pow_ne_zero k X_ne_zero) hH,natDegree_X_pow]
  have hLow : E.degree < (X^k*H).degree := by
    rw [hShiftDegree]
    apply (row_low_error_bounded k d u v f g hu hv).trans_le
    exact_mod_cast Nat.add_le_add_left hGap k
  have hSplit : u*f+v*g = X^k*H+E := row_split_low_high k u v f g
  have hNat : (u*f+v*g).natDegree = k+H.natDegree := by
    rw [hSplit,natDegree_add_eq_left_of_degree_lt hLow,hShiftNatDegree]
  have hCoeff : (u*f+v*g).coeff (k+H.natDegree) = (X^k*H).coeff (k+H.natDegree) := by
    have hz := (degree_lt_iff_coeff_zero _ (k+d)).mp (row_low_error_bounded k d u v f g hu hv)
      (k+H.natDegree) (Nat.add_le_add_left hGap k)
    change E.coeff (k+H.natDegree) = 0 at hz
    have he := congrArg (fun p : K[X] => p.coeff (k+H.natDegree)) hSplit
    simpa only [coeff_add,hz,add_zero] using he
  have hLeading : (u*f+v*g).leadingCoeff = H.leadingCoeff := by
    calc
      (u*f+v*g).leadingCoeff = (u*f+v*g).coeff (k+H.natDegree) := by
        simpa only [hNat] using (show (u*f+v*g).coeff (u*f+v*g).natDegree =
          (u*f+v*g).leadingCoeff from coeff_natDegree).symm
      _ = (X^k*H).coeff (k+H.natDegree) := hCoeff
      _ = (X^k*H).leadingCoeff := by
        rw [← hShiftNatDegree]
        exact coeff_natDegree
      _ = H.leadingCoeff := by simp
  refine ⟨hNat,hLeading,?_⟩
  apply leadingCoeff_ne_zero.mp
  rw [hLeading]
  exact leadingCoeff_ne_zero.mpr hH

theorem partial_first_ne_zero (cut : ℕ) (f g : K[X]) (hf : f ≠ 0) :
    (act (partialTransform cut f g) f g).1 ≠ 0 := by
  classical
  rw [partialTransform]
  split_ifs with h
  · simpa only [act_identity] using hf
  · rw [act_compose,act_division_step]
    exact partial_first_ne_zero cut g (f%g) (by intro hg; apply h; exact Or.inl hg)
termination_by pairRank g
decreasing_by exact pairRank_mod_lt _ _ (by intro hg; apply h; exact Or.inl hg)

theorem highPart_ne_zero (k : ℕ) (f : K[X]) (hf : f ≠ 0) (hk : k ≤ f.natDegree) : highPart k f ≠ 0 := by
  intro hz
  have hDegree := (divByMonic_eq_zero_iff (monic_X_pow k)).mp hz
  rw [degree_eq_natDegree hf,degree_X_pow] at hDegree
  have hn : f.natDegree < k := by exact_mod_cast hDegree
  omega

theorem computed_partial_first_leading_stable (k cut : ℕ) (f g : K[X])
    (hf : f ≠ 0) (hk : k ≤ f.natDegree)
    (hOrder : g.natDegree ≤ f.natDegree) (hCut : cut ≤ f.natDegree-k)
    (hHalf : f.natDegree-k ≤ 2*cut) :
    let T := partialTransform cut (highPart k f) (highPart k g)
    (act T f g).1.natDegree = k+(act T (highPart k f) (highPart k g)).1.natDegree ∧
      (act T f g).1.leadingCoeff = (act T (highPart k f) (highPart k g)).1.leadingCoeff ∧
      (act T f g).1 ≠ 0 := by
  let T := partialTransform cut (highPart k f) (highPart k g)
  let H := (act T (highPart k f) (highPart k g)).1
  have hHiOrder : (highPart k g).natDegree ≤ (highPart k f).natDegree := by
    rw [highPart_natDegree,highPart_natDegree]
    omega
  have hHiCut : cut ≤ (highPart k f).natDegree := by simpa only [highPart_natDegree] using hCut
  have hB := partialTransform_cut_bound cut (highPart k f) (highPart k g) hHiOrder hHiCut
  rw [highPart_natDegree] at hB
  have hFirst := partial_first_natDegree_ge cut (highPart k f) (highPart k g) hHiCut
  change cut ≤ H.natDegree at hFirst
  have hH : H ≠ 0 := partial_first_ne_zero cut (highPart k f) (highPart k g) (highPart_ne_zero k f hf hk)
  have hGap : f.natDegree-k-cut ≤ H.natDegree := by omega
  exact row_leading_stable k (f.natDegree-k-cut) T.a T.b f g hB.1 hB.2.1 hH hGap

end NLAPolynomialHalfGcdLeading

end
