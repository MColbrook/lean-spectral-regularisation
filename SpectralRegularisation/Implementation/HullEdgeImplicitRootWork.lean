module

public import SpectralRegularisation.Implementation.TropicalRootCertificateWork
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace NLAHullEdgeImplicitRoot

/-- A mathematical interpretation of an implicit powered-root input.
    This function is never an instruction or an evaluated machine operand. -/
def positiveRoot (A : ℝ) (p : ℕ) : ℝ := Real.exp (Real.log A/(p : ℝ))

theorem positiveRoot_pos (A : ℝ) (p : ℕ) : 0 < positiveRoot A p := Real.exp_pos _

theorem positiveRoot_pow (A : ℝ) (p : ℕ) (hA : 0 < A) (hp : 0 < p) :
    positiveRoot A p ^ p = A := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  rw [positiveRoot,← Real.exp_nat_mul]
  have hId : (p : ℝ)*(Real.log A/(p : ℝ)) = Real.log A := by field_simp
  rw [hId,Real.exp_log hA]

theorem positiveRoot_eq_rpow (A : ℝ) (p : ℕ) (hA : 0 < A) :
    positiveRoot A p = A ^ (1/(p : ℝ)) := by
  rw [positiveRoot,Real.rpow_def_of_pos hA]
  congr 1
  ring

/-- Reuse the checked norm-square edge formula, retaining its factor two
    and exact natural exponent rather than assuming a powered-root witness. -/
theorem positiveRoot_edge_formula (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (k N : ℕ) (hk : 0 < k) (hN : 0 < N) :
    positiveRoot (Complex.normSq u/Complex.normSq v) (2*k*N) =
      Real.exp ((Real.log ‖u‖-Real.log ‖v‖)/(k : ℝ)/(N : ℝ)) := by
  rw [positiveRoot_eq_rpow _ _ (div_pos (Complex.normSq_pos.mpr hu) (Complex.normSq_pos.mpr hv))]
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    NLATropicalRootCertificate.edge_radius_formula u v hu hv k N hk hN

end NLAHullEdgeImplicitRoot

end
