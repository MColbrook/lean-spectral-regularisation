module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdAlgebraWork
public import SpectralRegularisation.Implementation.NewtonReciprocalWork

@[expose] public section

/-! Exact high-part lifting for polynomial row transformations. These
are algebraic truncation facts for balanced half-GCD refinement; no
balanced algorithm, machine execution or complexity is assumed. -/

noncomputable section

namespace NLAPolynomialHalfGcdLift

open Polynomial NLANewtonReciprocal NLAPolynomialHalfGcdAlgebra

variable {K : Type*} [Field K]

def highPart (k : ℕ) (f : K[X]) : K[X] := f /ₘ X^k

theorem split_low_high (k : ℕ) (f : K[X]) :
    f = truncate k f+X^k*highPart k f := by
  simpa only [truncate,highPart,mul_comm] using (modByMonic_add_div f (X^k)).symm

theorem product_degree_lt_counts (d k : ℕ) (f g : K[X])
    (hf : f.degree < (d : WithBot ℕ)) (hg : g.degree < (k : WithBot ℕ)) :
    (f*g).degree < ((d+k : ℕ) : WithBot ℕ) := by
  by_cases hf0 : f = 0
  · simp [hf0]
  by_cases hg0 : g = 0
  · simp [hg0]
  rw [degree_eq_natDegree hf0] at hf
  rw [degree_eq_natDegree hg0] at hg
  have hfn : f.natDegree < d := by exact_mod_cast hf
  have hgn : g.natDegree < k := by exact_mod_cast hg
  rw [degree_eq_natDegree (mul_ne_zero hf0 hg0),natDegree_mul hf0 hg0]
  exact_mod_cast (show f.natDegree+g.natDegree < d+k by omega)

theorem sum_degree_lt_count (n : ℕ) (f g : K[X])
    (hf : f.degree < (n : WithBot ℕ)) (hg : g.degree < (n : WithBot ℕ)) :
    (f+g).degree < (n : WithBot ℕ) :=
  (degree_add_le f g).trans_lt (max_lt_iff.mpr ⟨hf,hg⟩)

theorem row_low_error_bound (k d : ℕ) (u v f g : K[X])
    (hu : u.degree < (d : WithBot ℕ)) (hv : v.degree < (d : WithBot ℕ)) :
    (u*truncate k f+v*truncate k g).degree < ((k+d : ℕ) : WithBot ℕ) := by
  apply sum_degree_lt_count
  · simpa only [Nat.add_comm d k] using product_degree_lt_counts d k u (truncate k f) hu (truncate_degree k f)
  · simpa only [Nat.add_comm d k] using product_degree_lt_counts d k v (truncate k g) hv (truncate_degree k g)

theorem row_split_low_high (k : ℕ) (u v f g : K[X]) :
    u*f+v*g = X^k*(u*highPart k f+v*highPart k g)+(u*truncate k f+v*truncate k g) := by
  calc
    u*f+v*g = u*(truncate k f+X^k*highPart k f)+v*(truncate k g+X^k*highPart k g) :=
      congrArg₂ (·+·) (congrArg (u*·) (split_low_high k f)) (congrArg (v*·) (split_low_high k g))
    _ = _ := by ring

theorem row_high_coefficients (k d : ℕ) (u v f g : K[X])
    (hu : u.degree < (d : WithBot ℕ)) (hv : v.degree < (d : WithBot ℕ))
    (i : ℕ) (hi : k+d ≤ i) :
    (u*f+v*g).coeff i = (X^k*(u*highPart k f+v*highPart k g)).coeff i := by
  have hz := (degree_lt_iff_coeff_zero _ (k+d)).mp (row_low_error_bound k d u v f g hu hv) i hi
  have h := congrArg (fun p : K[X] => p.coeff i) (row_split_low_high k u v f g)
  simpa only [coeff_add,hz,add_zero] using h

theorem transform_high_coefficients (k d : ℕ) (T : Transform K) (f g : K[X])
    (ha : T.a.degree < (d : WithBot ℕ)) (hb : T.b.degree < (d : WithBot ℕ))
    (hc : T.c.degree < (d : WithBot ℕ)) (hd : T.d.degree < (d : WithBot ℕ))
    (i : ℕ) (hi : k+d ≤ i) :
    (act T f g).1.coeff i = (X^k*(act T (highPart k f) (highPart k g)).1).coeff i ∧
    (act T f g).2.coeff i = (X^k*(act T (highPart k f) (highPart k g)).2).coeff i :=
  ⟨row_high_coefficients k d T.a T.b f g ha hb i hi,
   row_high_coefficients k d T.c T.d f g hc hd i hi⟩

end NLAPolynomialHalfGcdLift

end
