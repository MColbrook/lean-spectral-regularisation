module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdLiftWork

@[expose] public section

/-! Degree bounds for the explicitly computed degree-cut reference
transformation. These are correctness bounds needed for balanced high-part
lifting, not a fast half-GCD implementation or an instruction clock. -/

noncomputable section

namespace NLAPolynomialHalfGcdBounds

open Polynomial NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdLift
  NLAPolynomialResultantEuclid

variable {K : Type*} [Field K]

def Bounded (n : ℕ) (T : Transform K) : Prop :=
  T.a.degree ≤ (n : WithBot ℕ) ∧ T.b.degree ≤ (n : WithBot ℕ) ∧
    T.c.degree ≤ (n : WithBot ℕ) ∧ T.d.degree ≤ (n : WithBot ℕ)

theorem Bounded.mono {d e : ℕ} {T : Transform K} (h : Bounded d T) (hde : d ≤ e) : Bounded e T := by
  have hcast : (d : WithBot ℕ) ≤ (e : WithBot ℕ) := by exact_mod_cast hde
  exact ⟨h.1.trans hcast,h.2.1.trans hcast,h.2.2.1.trans hcast,h.2.2.2.trans hcast⟩

theorem product_degree_le_counts (d e : ℕ) (f g : K[X])
    (hf : f.degree ≤ (d : WithBot ℕ)) (hg : g.degree ≤ (e : WithBot ℕ)) :
    (f*g).degree ≤ ((d+e : ℕ) : WithBot ℕ) := by
  calc
    (f*g).degree ≤ f.degree+g.degree := degree_mul_le f g
    _ ≤ (d : WithBot ℕ)+(e : WithBot ℕ) := add_le_add hf hg
    _ = ((d+e : ℕ) : WithBot ℕ) := by norm_cast

theorem sum_degree_le_count (n : ℕ) (f g : K[X])
    (hf : f.degree ≤ (n : WithBot ℕ)) (hg : g.degree ≤ (n : WithBot ℕ)) :
    (f+g).degree ≤ (n : WithBot ℕ) :=
  (degree_add_le f g).trans (max_le hf hg)

theorem bounded_identity : Bounded 0 (identity : Transform K) := by simp [Bounded,identity]

theorem bounded_compose (d e : ℕ) (S T : Transform K) (hS : Bounded d S) (hT : Bounded e T) :
    Bounded (d+e) (compose S T) := by
  exact ⟨sum_degree_le_count _ _ _
      (product_degree_le_counts d e _ _ hS.1 hT.1)
      (product_degree_le_counts d e _ _ hS.2.1 hT.2.2.1),
    sum_degree_le_count _ _ _
      (product_degree_le_counts d e _ _ hS.1 hT.2.1)
      (product_degree_le_counts d e _ _ hS.2.1 hT.2.2.2),
    sum_degree_le_count _ _ _
      (product_degree_le_counts d e _ _ hS.2.2.1 hT.1)
      (product_degree_le_counts d e _ _ hS.2.2.2 hT.2.2.1),
    sum_degree_le_count _ _ _
      (product_degree_le_counts d e _ _ hS.2.2.1 hT.2.1)
      (product_degree_le_counts d e _ _ hS.2.2.2 hT.2.2.2)⟩

theorem bounded_division_step (f g : K[X]) (hg : g ≠ 0) :
    Bounded (f.natDegree-g.natDegree) (step (f/g)) := by
  have hq : (f/g).degree ≤ ((f.natDegree-g.natDegree : ℕ) : WithBot ℕ) := by
    rw [← field_quotient_natDegree f g hg]
    exact degree_le_natDegree
  have hNat : (0 : WithBot ℕ) ≤ ((f.natDegree-g.natDegree : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.zero_le _
  simpa only [Bounded,step,degree_zero,degree_one,degree_neg] using
    (show (⊥ : WithBot ℕ) ≤ _ ∧ (0 : WithBot ℕ) ≤ _ ∧ (0 : WithBot ℕ) ≤ _ ∧ (f/g).degree ≤ _ from
      ⟨bot_le,hNat,hNat,hq⟩)

theorem remainder_natDegree_le_divisor (f g : K[X]) (hg : g ≠ 0) : (f%g).natDegree ≤ g.natDegree := by
  by_cases hr : f%g = 0
  · simp [hr]
  · have hd := degree_mod_lt f hg
    rw [degree_eq_natDegree hr,degree_eq_natDegree hg] at hd
    have hn : (f%g).natDegree < g.natDegree := by exact_mod_cast hd
    omega

theorem partial_first_natDegree_le (cut : ℕ) (f g : K[X]) (hOrder : g.natDegree ≤ f.natDegree) :
    (act (partialTransform cut f g) f g).1.natDegree ≤ f.natDegree := by
  classical
  rw [partialTransform]
  split_ifs with h
  · simp [act_identity]
  · rw [act_compose,act_division_step]
    have hg : g ≠ 0 := by intro hz; apply h; exact Or.inl hz
    exact (partial_first_natDegree_le cut g (f%g) (remainder_natDegree_le_divisor f g hg)).trans hOrder
termination_by pairRank g
decreasing_by exact pairRank_mod_lt _ _ (by intro hg; apply h; exact Or.inl hg)

theorem partial_first_natDegree_ge (cut : ℕ) (f g : K[X]) (hCut : cut ≤ f.natDegree) :
    cut ≤ (act (partialTransform cut f g) f g).1.natDegree := by
  classical
  rw [partialTransform]
  split_ifs with h
  · simpa only [act_identity] using hCut
  · rw [act_compose,act_division_step]
    apply partial_first_natDegree_ge cut g (f%g)
    omega
termination_by pairRank g
decreasing_by exact pairRank_mod_lt _ _ (by intro hg; apply h; exact Or.inl hg)

theorem partialTransform_degree_bound (cut : ℕ) (f g : K[X]) (hOrder : g.natDegree ≤ f.natDegree) :
    Bounded (f.natDegree-(act (partialTransform cut f g) f g).1.natDegree)
      (partialTransform cut f g) := by
  classical
  rw [partialTransform]
  split_ifs with h
  · simpa only [act_identity,Nat.sub_self] using (bounded_identity : Bounded 0 (identity : Transform K))
  · rw [act_compose,act_division_step]
    have hg : g ≠ 0 := by intro hz; apply h; exact Or.inl hz
    have hChildOrder := remainder_natDegree_le_divisor f g hg
    have hChild := partialTransform_degree_bound cut g (f%g) hChildOrder
    have hFirst := partial_first_natDegree_le cut g (f%g) hChildOrder
    have hCompose := bounded_compose _ _ _ _ hChild (bounded_division_step f g hg)
    have hTelescopes :
        g.natDegree-(act (partialTransform cut g (f%g)) g (f%g)).1.natDegree+
          (f.natDegree-g.natDegree) =
        f.natDegree-(act (partialTransform cut g (f%g)) g (f%g)).1.natDegree := by omega
    simpa only [hTelescopes] using hCompose
termination_by pairRank g
decreasing_by exact pairRank_mod_lt _ _ (by intro hg; apply h; exact Or.inl hg)

theorem partialTransform_cut_bound (cut : ℕ) (f g : K[X]) (hOrder : g.natDegree ≤ f.natDegree)
    (hCut : cut ≤ f.natDegree) : Bounded (f.natDegree-cut) (partialTransform cut f g) := by
  apply (partialTransform_degree_bound cut f g hOrder).mono
  have hFirst := partial_first_natDegree_ge cut f g hCut
  omega

theorem highPart_natDegree (k : ℕ) (f : K[X]) : (highPart k f).natDegree = f.natDegree-k := by
  rw [highPart,natDegree_divByMonic f (monic_X_pow k),natDegree_X_pow]

/-- The row-size premises of the lifting theorem are now derived for the
computed reference transformation of the actual high parts. -/
theorem computed_partial_high_coefficients (k cut : ℕ) (f g : K[X])
    (hOrder : g.natDegree ≤ f.natDegree) (hCut : cut ≤ f.natDegree-k)
    (i : ℕ) (hi : k+(f.natDegree-k-cut+1) ≤ i) :
    let T := partialTransform cut (highPart k f) (highPart k g)
    (act T f g).1.coeff i = (X^k*(act T (highPart k f) (highPart k g)).1).coeff i ∧
    (act T f g).2.coeff i = (X^k*(act T (highPart k f) (highPart k g)).2).coeff i := by
  have hHiOrder : (highPart k g).natDegree ≤ (highPart k f).natDegree := by
    rw [highPart_natDegree,highPart_natDegree]
    omega
  have hHiCut : cut ≤ (highPart k f).natDegree := by simpa only [highPart_natDegree] using hCut
  have hB := partialTransform_cut_bound cut (highPart k f) (highPart k g) hHiOrder hHiCut
  rw [highPart_natDegree] at hB
  have hInc : ((f.natDegree-k-cut : ℕ) : WithBot ℕ) < ((f.natDegree-k-cut+1 : ℕ) : WithBot ℕ) := by
    exact_mod_cast Nat.lt_succ_self (f.natDegree-k-cut)
  exact transform_high_coefficients k (f.natDegree-k-cut+1) _ f g
    (hB.1.trans_lt hInc) (hB.2.1.trans_lt hInc)
    (hB.2.2.1.trans_lt hInc) (hB.2.2.2.trans_lt hInc) i hi

end NLAPolynomialHalfGcdBounds

end
