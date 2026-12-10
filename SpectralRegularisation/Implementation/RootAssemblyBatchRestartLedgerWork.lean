module

public import SpectralRegularisation.Implementation.RootAssemblyBatchCorrectedWindowWork
public import SpectralRegularisation.Implementation.RootAssemblyBatchReferenceGainsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.PricedIteration
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator

/-- A completed nonempty batch re-enters the existing individual-round
ledger with q+2 charged changes. The zero-update exit gets the same
bootstrap bounds, without claiming a positive increment in its ledger. -/
theorem close_corrected_batch (p : Parameters) (acc : accelerated p) {A base : CMatrix p.n}
    {j q : ℕ} {x start pending next : Point p.n} (seed : TerminalSeed p A base) (old : TerminalLedger p base j x)
    (size : q≤paperK p.n) (sp : start.E=x.E) (ep : next.E=pending.E)
    (a : frob (start.B-x.B)≤eta p) (b : frob ((pending.B-start.B)-(pending.E-start.E))≤(q:ℝ)*eta p)
    (c : frob (next.B-pending.B)≤eta p) (motion : ‖pending.B-start.B‖≤2*(q:ℝ)*p.radius)
    (simple : next.B.charpoly.Separable) (pendingNZ : pending.B.charpoly.discr≠0)
    (starter : (1-1/(500*(p.n:ℝ)^3))*‖x.B.charpoly.discr‖≤‖start.B.charpoly.discr‖)
    (correct : (9/10:ℝ)*‖pending.B.charpoly.discr‖≤‖next.B.charpoly.discr‖)
    (updates : potential p start+(q:ℝ)*(paperM p.n p.depth:ℝ)/25≤potential p pending) :
    j+q+2<T p ∧ frob next.E<p.delta/(2:ℝ)^10 ∧ ‖next.B-A‖<p.delta/3 ∧ ‖next.B‖<2 ∧
      G0 p<‖next.B.charpoly.discr‖ ∧ (0<q → TerminalLedger p base (j+q+2) next) := by
  have px := full_batch_proxy_bound p old sp ep a b c
  have norm := full_batch_norm_bound p acc seed old size a motion c
  have count := batch_change_count seed old size
  have priorNZ := NLABrentKungPencilAlgebra.monic_separable_discr_ne_zero _ x.B.charpoly_monic old.simple
  have nextNZ := NLABrentKungPencilAlgebra.monic_separable_discr_ne_zero _ next.B.charpoly_monic simple
  obtain ⟨g0,good⟩ := corrected_batch_gain p acc q x start pending next priorNZ pendingNZ sp ep starter correct updates
  have realCount : ((j+q+2:ℕ):ℝ)≤(T p:ℝ) := by exact_mod_cast count.le
  have nonneg : 0≤(q:ℝ)*(paperM p.n p.depth:ℝ) := by positivity
  have lower : Real.log ‖base.charpoly.discr‖-2≤potential p next := by
    linarith only [old.gain,g0,nonneg,Nat.cast_nonneg j (α:=ℝ)]
  obtain ⟨pr,close,sharp,disc,_⟩ := bootstrap_from_derived_floor p A base next seed.input_bound seed.perturbation
    seed.discriminant nextNZ norm (px.trans (mul_le_mul_of_nonneg_right realCount (eta_positive p).le)) lower
  refine ⟨count,pr,close,sharp,disc,?_⟩
  intro qp
  refine ⟨px,?_,simple,norm⟩
  have mBig : (32768:ℝ)≤paperM p.n p.depth := by exact_mod_cast paperM_accelerated_lower p acc
  have qBig : (1:ℝ)≤q := by exact_mod_cast qp
  have mass := mul_le_mul_of_nonneg_left mBig (Nat.cast_nonneg q (α:=ℝ))
  push_cast
  linarith only [old.gain,good qp,mass,qBig]
end NLARootBatch.PricedIteration
end
