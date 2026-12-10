module

public import SpectralRegularisation

@[expose] public section

/-! Degree-halving identity used by BJMS2017 Figure1. Source: Bostan, Jeannerod, Mouilleron
and Schost (2017), doi:10.1137/16M1062855. No runtime/cost claim. -/
set_option autoImplicit false
noncomputable section
namespace NLABatchedPolynomialSplit
open Polynomial
open scoped BigOperators Classical

variable {K : Type*} [Field K]

def low (h : ℕ) (p : K[X]) : K[X] := p %ₘ X^h
def high (h : ℕ) (p : K[X]) : K[X] := p /ₘ X^h

theorem low_degree_lt (h : ℕ) (p : K[X]) : (low h p).degree<h := by
  simpa only [low,Polynomial.degree_X_pow] using
    Polynomial.degree_modByMonic_lt p (Polynomial.monic_X_pow h)

theorem degree_product_lt_add (p q : K[X]) (a b : ℕ)
    (hp : p.degree<a) (hq : q.degree<b) : (p*q).degree<((a+b : ℕ) : WithBot ℕ) := by
  by_cases hp0 : p=0
  · simp [hp0]
  by_cases hq0 : q=0
  · simp [hq0]
  apply (Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero hp0 hq0)).mp
  have hpn := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp
  have hqn := (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr hq
  have hm : (p*q).natDegree ≤ p.natDegree+q.natDegree := Polynomial.natDegree_mul_le
  exact hm.trans_lt (Nat.add_lt_add hpn hqn)

theorem degree_shift_lt_add (p : K[X]) (a b : ℕ)
    (hp : p.degree<b) : (X^a*p).degree<((a+b : ℕ) : WithBot ℕ) := by
  by_cases hp0 : p=0
  · simp [hp0]
  apply (Polynomial.natDegree_lt_iff_degree_lt
    (mul_ne_zero (Polynomial.monic_X_pow a).ne_zero hp0)).mp
  have hpn := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp
  have hm : ((X^a : K[X])*p).natDegree ≤ (X^a : K[X]).natDegree+p.natDegree :=
    Polynomial.natDegree_mul_le
  simp only [Polynomial.natDegree_X_pow] at hm
  exact hm.trans_lt (Nat.add_lt_add_left hpn a)

theorem split_decomposition (h : ℕ) (p : K[X]) :
    p=low h p+X^h*high h p :=
  (Polynomial.modByMonic_add_div p (X^h)).symm

/-- The cross term is the only recursive task. This identity holds for
arbitrary input polynomials, including h=0, with no supplied degree witness. -/
theorem product_mod_split (h : ℕ) (p q : K[X]) :
    (p*q) %ₘ X^(h+h)=
      low h p*low h q+
      X^h*((low h p*high h q+high h p*low h q) %ₘ X^h) := by
  let p0 := low h p
  let p1 := high h p
  let q0 := low h q
  let q1 := high h q
  let cross := p0*q1+p1*q0
  let target := p0*q0+X^h*(cross %ₘ X^h)
  have hP : p=p0+X^h*p1 := split_decomposition h p
  have hQ : q=q0+X^h*q1 := split_decomposition h q
  have hProductDegree : (p0*q0).degree<h+h :=
    degree_product_lt_add p0 q0 h h (low_degree_lt h p) (low_degree_lt h q)
  have hCrossDegree : (cross %ₘ X^h).degree<h := by
    simpa only [Polynomial.degree_X_pow] using
      Polynomial.degree_modByMonic_lt cross (Polynomial.monic_X_pow h)
  have hTargetDegree : target.degree<(X^(h+h) : K[X]).degree := by
    rw [Polynomial.degree_X_pow]
    exact (Polynomial.degree_add_le _ _).trans_lt
      (max_lt hProductDegree (degree_shift_lt_add _ h h hCrossDegree))
  have hDiff : p*q-target=X^(h+h)*(p1*q1+cross /ₘ X^h) := by
    dsimp only [target]
    rw [Polynomial.modByMonic_eq_sub_mul_div cross (X^h),hP,hQ,pow_add]
    dsimp only [cross]
    ring
  have hDiv : (X^(h+h) : K[X]) ∣ p*q-target := ⟨p1*q1+cross /ₘ X^h,hDiff⟩
  have he := Polynomial.modByMonic_eq_of_dvd_sub (Polynomial.monic_X_pow (h+h)) hDiv
  rw [(Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow (h+h))).2 hTargetDegree] at he
  exact he

theorem sum_modByMonic {ι : Type*} (s : Finset ι) (f : ι → K[X]) (q : K[X]) :
    (∑ i ∈ s,f i) %ₘ q=∑ i ∈ s,f i %ₘ q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha,Polynomial.add_modByMonic,ih]

end NLABatchedPolynomialSplit

