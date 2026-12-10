module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic

@[expose] public section

/-! AI exact affine transport for all iterated derivatives; r=0 is allowed
in the identity, and nonzero r is explicit in the root-transport corollary. -/
noncomputable section
namespace NLADerivativeAffineTransport

theorem iterate_derivative_comp_affine (p : Polynomial ℂ) (r c : ℂ) (l : ℕ) :
    ((Polynomial.derivative)^[l] (p.comp (Polynomial.C c+Polynomial.C r*Polynomial.X)))=
      Polynomial.C (r^l)*(((Polynomial.derivative)^[l] p).comp
        (Polynomial.C c+Polynomial.C r*Polynomial.X)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply',ih]
    rw [Polynomial.derivative_C_mul,Polynomial.derivative_comp]
    have hLinear : (Polynomial.C c+Polynomial.C r*Polynomial.X).derivative=Polynomial.C r := by simp
    rw [hLinear,Function.iterate_succ_apply',pow_succ,map_mul]
    ring

theorem derivative_root_transport (p : Polynomial ℂ) (r c z : ℂ) (l : ℕ)
    (hr : r≠0)
    (h : ((Polynomial.derivative)^[l] (p.comp (Polynomial.C c+Polynomial.C r*Polynomial.X))).IsRoot z) :
    ((Polynomial.derivative)^[l] p).IsRoot (c+r*z) := by
  have hEval := congrArg (fun f : Polynomial ℂ => f.eval z) (iterate_derivative_comp_affine p r c l)
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_X] at hEval
  have hz : r^l*(((Polynomial.derivative)^[l] p).eval (c+r*z))=0 := by
    rw [← hEval]
    exact h
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hr)

end NLADerivativeAffineTransport
end
