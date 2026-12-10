module

public import SpectralRegularisation.Implementation.RootAssemblyBatchPendingRadiusWork
public import SpectralRegularisation.Implementation.RootTerminalInductiveLedgerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.PricedIteration
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator

theorem full_batch_proxy_bound (p : Parameters) {base : CMatrix p.n} {j q : ℕ}
    {x start pending next : Point p.n} (old : TerminalLedger p base j x)
    (se : start.E=x.E) (fe : next.E=pending.E) (starter : frob (start.B-x.B)≤eta p)
    (inside : frob ((pending.B-start.B)-(pending.E-start.E))≤(q:ℝ)*eta p)
    (correction : frob (next.B-pending.B)≤eta p) :
    proxyError base next≤((j+q+2:ℕ):ℝ)*eta p := by
  let a := x.B-base-x.E
  let b := start.B-x.B
  let c := (pending.B-start.B)-(pending.E-start.E)
  let d := next.B-pending.B
  have eq : next.B-base-next.E=((a+b)+c)+d := by dsimp [a,b,c,d];rw [fe,se];abel
  unfold proxyError
  rw [eq]
  have prior : frob a≤(j:ℝ)*eta p := old.proxy
  have mid : frob c≤(q:ℝ)*eta p := inside
  have first : frob b≤eta p := starter
  have last : frob d≤eta p := correction
  push_cast
  linarith only [frob_add_le a b,frob_add_le (a+b) c,frob_add_le (a+b+c) d,prior,first,mid,last]

theorem full_batch_norm_bound (p : Parameters) (acc : accelerated p) {A base : CMatrix p.n} {j q : ℕ}
    {x start pending next : Point p.n} (seed : TerminalSeed p A base) (old : TerminalLedger p base j x)
    (qsmall : q≤paperK p.n) (starter : frob (start.B-x.B)≤eta p)
    (inside : ‖pending.B-start.B‖≤2*(q:ℝ)*p.radius) (correction : frob (next.B-pending.B)≤eta p) :
    ‖next.B‖≤2 := by
  have radius := total_pending_radius p acc qsmall
  have window := (terminal_ledger_window seed old).2.1
  have small := NLARootOldPoleInitialBounds.eta_le_delta_div p.n p.L p.delta (show 1≤p.n by have :=p.order;omega)
    p.level_positive p.delta_positive.le
  have init := (norm_sub_norm_le start.B x.B).trans ((operator_le_frob _).trans starter)
  have final := (norm_sub_norm_le next.B pending.B).trans ((operator_le_frob _).trans correction)
  have drift := (norm_sub_norm_le pending.B start.B).trans inside
  have prior := norm_sub_norm_le x.B A
  change eta p≤p.delta/(2:ℝ)^30 at small
  nlinarith only [radius,window,small,init,final,drift,prior,seed.input_bound,p.delta_half,p.delta_positive]

theorem batch_change_count {p : Parameters} {A base : CMatrix p.n} {j q : ℕ} {x : Point p.n}
    (seed : TerminalSeed p A base) (old : TerminalLedger p base j x) (qsmall : q≤paperK p.n) :
    j+q+2<T p := by
  have nz := NLABrentKungPencilAlgebra.monic_separable_discr_ne_zero _ x.B.charpoly_monic old.simple
  have hi := potential_upper p base x seed.discriminant nz old.norm
  have oldCount : (j:ℝ)<2*(p.n:ℝ)^2*(p.L:ℝ) := by linarith only [old.gain,hi]
  have ji : j<2*p.n^2*p.L := by exact_mod_cast oldCount
  have n1 : 1≤p.n := by have :=p.order;omega
  have rank : q≤p.n := qsmall.trans (NLARootPhaseParameters.phaseK_upper _ n1)
  have one : p.n≤p.n^2 := by simpa [pow_two] using Nat.le_mul_of_pos_right p.n n1
  have grow : p.n^2≤p.n^2*p.L := Nat.le_mul_of_pos_right _ p.level_positive
  have nm := one.trans grow
  change j+q+2<65536*p.n^2*p.L
  rw [show 65536*p.n^2*p.L=65536*(p.n^2*p.L) by ring]
  rw [show 2*p.n^2*p.L=2*(p.n^2*p.L) by ring] at ji
  omega
end NLARootBatch.PricedIteration
end
