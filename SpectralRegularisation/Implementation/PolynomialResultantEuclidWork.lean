module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact resultant reduction identities and a terminating mathematical
reference recurrence. No RAM execution or fast Euclidean-cost claim is made.
These identities are intended for batched half-GCD control and for checking
the outputs of the separately verified ordinary-array division client. -/

noncomputable section

namespace NLAPolynomialResultantEuclid

open Polynomial

variable {K : Type*} [Field K]

def standardResultant (f g : K[X]) : K := resultant f g f.natDegree g.natDegree

theorem standardResultant_comm (f g : K[X]) :
    standardResultant f g = (-1)^(f.natDegree*g.natDegree)*standardResultant g f := by
  exact resultant_comm f g f.natDegree g.natDegree

theorem standardResultant_C_right (f : K[X]) (c : K) :
    standardResultant f (C c) = c^f.natDegree := by
  simp [standardResultant]

theorem standardResultant_zero_right (f : K[X]) :
    standardResultant f 0 = (0:K)^f.natDegree := by
  simpa using standardResultant_C_right f (0:K)

theorem field_quotient_natDegree (f g : K[X]) (hg : g ≠ 0) :
    (f/g).natDegree = f.natDegree-g.natDegree := by
  have hc : g.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hg)
  have hn : (g*C g.leadingCoeff⁻¹).natDegree = g.natDegree := by
    rw [mul_comm]
    exact natDegree_C_mul hc
  rw [div_def, natDegree_C_mul hc,
    natDegree_divByMonic f (monic_mul_leadingCoeff_inv hg), hn]

theorem field_remainder_natDegree_le (f g : K[X]) : (f%g).natDegree ≤ f.natDegree := by
  rw [mod_def]
  exact natDegree_modByMonic_le_left

theorem resultant_remainder_same_degree (f g : K[X]) (hg : g ≠ 0) :
    resultant g f g.natDegree f.natDegree = resultant g (f%g) g.natDegree f.natDegree := by
  by_cases h : f.natDegree < g.natDegree
  · have hDegree : f.degree < g.degree := by
      rw [degree_eq_natDegree hg]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast h)
    rw [(mod_eq_self_iff hg).mpr hDegree]
  · have hQuot := field_quotient_natDegree f g hg
    have hBound : (f/g).natDegree+g.natDegree ≤ f.natDegree := by omega
    have hAdd := resultant_add_mul_right (f := g) (g := f%g) (p := f/g)
      (m := g.natDegree) (n := f.natDegree) hBound le_rfl
    have hIdentity : f%g+g*(f/g) = f := by
      simpa [mul_comm, add_comm] using (EuclideanDomain.mod_add_div f g)
    rw [hIdentity] at hAdd
    exact hAdd

theorem resultant_remainder_degree_adjust (f g : K[X]) (hg : g ≠ 0) :
    resultant g f g.natDegree f.natDegree =
      g.leadingCoeff^(f.natDegree-(f%g).natDegree)*standardResultant g (f%g) := by
  rw [resultant_remainder_same_degree f g hg]
  have hr := field_remainder_natDegree_le f g
  have hAdjust := resultant_add_right_deg (f := g) (g := f%g)
    (m := g.natDegree) (n := (f%g).natDegree)
    (k := f.natDegree-(f%g).natDegree) le_rfl
  simpa only [Nat.add_sub_of_le hr, coeff_natDegree, standardResultant] using hAdjust

theorem standardResultant_euclidean_step (f g : K[X]) (hg : g ≠ 0) :
    standardResultant f g = (-1)^(f.natDegree*g.natDegree)*
      g.leadingCoeff^(f.natDegree-(f%g).natDegree)*standardResultant g (f%g) := by
  rw [standardResultant_comm f g]
  change (-1:K)^(f.natDegree*g.natDegree)*resultant g f g.natDegree f.natDegree = _
  rw [resultant_remainder_degree_adjust f g hg]
  ring

theorem constant_of_natDegree_zero (g : K[X]) (hg : g.natDegree = 0) : g = C (g.coeff 0) := by
  ext i
  cases i with
  | zero => simp
  | succ i =>
    simp only [coeff_C, Nat.succ_ne_zero, ite_false]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- A mathematical reference recurrence. Its eventual instruction
refinement must charge every division and degree discovery; no fast
runtime is inferred from termination or correctness. -/
def euclidResultant (f g : K[X]) : K :=
  if hg : g.natDegree = 0 then (g.coeff 0)^f.natDegree else
    (-1)^(f.natDegree*g.natDegree)*g.leadingCoeff^(f.natDegree-(f%g).natDegree)*
      euclidResultant g (f%g)
termination_by g.natDegree
decreasing_by exact natDegree_mod_lt _ (by assumption)

theorem euclidResultant_eq_standard (f g : K[X]) : euclidResultant f g = standardResultant f g := by
  rw [euclidResultant]
  split_ifs with h
  · calc
      (g.coeff 0)^f.natDegree = standardResultant f (C (g.coeff 0)) :=
        (standardResultant_C_right f (g.coeff 0)).symm
      _ = standardResultant f g := congrArg (standardResultant f) (constant_of_natDegree_zero g h).symm
  · rw [euclidResultant_eq_standard g (f%g)]
    exact (standardResultant_euclidean_step f g (by intro hg; apply h; simp [hg])).symm
termination_by g.natDegree
decreasing_by exact natDegree_mod_lt _ (by assumption)

end NLAPolynomialResultantEuclid

end
