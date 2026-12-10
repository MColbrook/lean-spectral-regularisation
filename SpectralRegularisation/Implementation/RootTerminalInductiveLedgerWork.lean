module

public import SpectralRegularisation.Implementation.RootTerminalSecondCorrectedBootstrapWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

structure TerminalSeed (p : Parameters) (A base : CMatrix p.n) : Prop where
  input_bound : ‖A‖≤1
  perturbation : ‖base-A‖<p.delta/4
  discriminant : (p.delta/(8*(p.n:ℝ)))^(d p)≤‖base.charpoly.discr‖

structure TerminalLedger (p : Parameters) (base : CMatrix p.n) (k : ℕ) (x : Point p.n) : Prop where
  proxy : proxyError base x≤(k:ℝ)*eta p
  gain : Real.log ‖base.charpoly.discr‖+(k:ℝ)≤potential p x
  simple : x.B.charpoly.Separable
  norm : ‖x.B‖≤2

theorem terminal_ledger_length {p : Parameters} {A base : CMatrix p.n} {k : ℕ} {x : Point p.n}
    (seed : TerminalSeed p A base) (h : TerminalLedger p base k x) : k<T p := by
  have nz:=NLABrentKungPencilAlgebra.monic_separable_discr_ne_zero _ x.B.charpoly_monic h.simple
  exact (count_from_derived_ledger p k k base x seed.discriminant nz h.norm
    (by linarith only [h.gain]) (by omega)).2

theorem terminal_ledger_window {p : Parameters} {A base : CMatrix p.n} {k : ℕ} {x : Point p.n}
    (seed : TerminalSeed p A base) (h : TerminalLedger p base k x) :
    frob x.E<p.delta/(2:ℝ)^10 ∧ ‖x.B-A‖<p.delta/3 ∧ ‖x.B‖<2 ∧ G0 p<‖x.B.charpoly.discr‖ ∧
      x.B.charpoly.Separable := by
  have nz:=NLABrentKungPencilAlgebra.monic_separable_discr_ne_zero _ x.B.charpoly_monic h.simple
  have kT:=terminal_ledger_length seed h
  have kR : (k:ℝ)≤(T p:ℝ):=by exact_mod_cast kT.le
  exact bootstrap_from_derived_floor p A base x seed.input_bound seed.perturbation seed.discriminant nz h.norm
    (h.proxy.trans (mul_le_mul_of_nonneg_right kR (eta_positive p).le))
    (by linarith only [h.gain,Nat.cast_nonneg k (α:=ℝ)])

theorem terminal_ledger_step {p : Parameters} {A base : CMatrix p.n} {k : ℕ} {x : Point p.n}
    (seed : TerminalSeed p A base) (h : TerminalLedger p base k x) (U C : CMatrix p.n)
    (step : ‖U‖≤2*p.radius) (tiny : frob C≤eta p)
    (simple : (x.B+U+C).charpoly.Separable)
    (progress : potential p x+1≤potential p ⟨x.B+U+C,x.E+U⟩) :
    TerminalLedger p base (k+1) ⟨x.B+U+C,x.E+U⟩ := by
  obtain ⟨_,close,_,_,_⟩:=terminal_ledger_window seed h
  have ub : ‖U‖≤p.delta/1024:=by linarith only [step,radius_small p,p.delta_positive]
  have cb : ‖C‖≤p.delta/(2:ℝ)^30:=(operator_le_frob _).trans (tiny.trans
    (NLARootOldPoleInitialBounds.eta_le_delta_div p.n p.L p.delta (by have:=p.order;omega) p.level_positive p.delta_positive.le))
  have small : ‖x.B+U+C‖≤2:=by
    have old : ‖x.B‖≤‖x.B-A‖+‖A‖:=by simpa using norm_add_le (x.B-A) A
    linarith only [norm_add_le (x.B+U) C,norm_add_le x.B U,old,seed.input_bound,close,ub,cb,p.delta_half]
  refine ⟨?_,?_,simple,small⟩
  · change frob (x.B+U+C-base-(x.E+U))≤_
    rw [show x.B+U+C-base-(x.E+U)=(x.B-base-x.E)+C by abel]
    have pr := h.proxy
    change frob (x.B-base-x.E)≤(k:ℝ)*eta p at pr
    push_cast
    linarith only [frob_add_le (x.B-base-x.E) C,tiny,pr]
  · push_cast
    linarith only [h.gain,progress]
end NLARootTerminalContinuation
end
