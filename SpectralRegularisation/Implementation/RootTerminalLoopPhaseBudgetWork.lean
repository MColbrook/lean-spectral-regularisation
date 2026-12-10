module

public import SpectralRegularisation.Implementation.RootTerminalLoopSpectrumWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionScoreBoundsWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentTrialNormPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection NLARootIndividualReference
  NLARootTerminalExecution NLARootTerminalPhase NLARootRecurrentSelector NLARootInstalledArrayViews
  NLARootFirstIndividualPencil NLARootTerminalDirection NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator BigOperators

theorem trace_pair_bound {n : ℕ} (X Y : CMatrix n) :
    ‖Matrix.trace (Xᴴ*Y)‖≤(n:ℝ)^2*‖X‖*‖Y‖ := by
  calc
    ‖Matrix.trace (Xᴴ*Y)‖ ≤ ∑ j : Fin n, ‖(Xᴴ*Y) j j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, (n:ℝ)*(‖X‖*‖Y‖) := by
      apply Finset.sum_le_sum
      intro j _
      rw [Matrix.mul_apply]
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _i : Fin n, ‖X‖*‖Y‖ := by
          apply Finset.sum_le_sum
          intro i _
          rw [norm_mul,Matrix.conjTranspose_apply,norm_star]
          exact mul_le_mul (entry_operator_bound X i j) (entry_operator_bound Y i j) (norm_nonneg _) (norm_nonneg _)
        _ = _ := by simp
    _ = _ := by simp;ring

theorem loop_phase_budget {p : Parameters} {A base : CMatrix p.n} {k : ℕ}
    (seed : TerminalSeed p A base) {x : Point p.n} (ledger : TerminalLedger p base k x)
    (F : CMatrix p.n) (F2 : ‖F‖≤2) {amp : ℕ} (ab : (amp:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget (coefficient p x.E F)) :
    (amp:ℝ)≤2+2^28*(p.n:ℝ)^4*(p.L:ℝ) := by
  have E0:=(terminal_ledger_window seed ledger).1
  have E : ‖x.E‖≤p.delta:=(operator_le_frob _).trans (by linarith only [E0,p.delta_positive])
  have hr:=p.radius_positive
  have hd:=p.delta_positive
  have tr:=trace_pair_bound x.E F
  have tr2 : ‖Matrix.trace (x.Eᴴ*F)‖≤(p.n:ℝ)^2*p.delta*2:=tr.trans (mul_le_mul (mul_le_mul_of_nonneg_left E (sq_nonneg _)) F2 (norm_nonneg _) (by positivity))
  have rad : p.radius≤p.delta:=by linarith only [radius_small p,p.delta_positive,p.radius_positive]
  have nu0 : 0≤nu p:=by dsimp [nu];positivity
  have hn : ‖coefficient p x.E F‖≤2*nu p*p.delta*((p.n:ℝ)^2*p.delta*2):=by
    rw [coefficient,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤2*nu p*p.radius)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left rad (by positivity)) tr2 (norm_nonneg _) (by positivity)
  have size : 2*nu p*p.delta*((p.n:ℝ)^2*p.delta*2)=2^26*(p.n:ℝ)^4*(p.L:ℝ):=by
    unfold nu
    field_simp [p.delta_positive.ne']
    <;> ring
  rw [size] at hn
  have real:=Complex.abs_re_le_norm (coefficient p x.E F)
  have imag:=Complex.abs_im_le_norm (coefficient p x.E F)
  unfold NLADyadicWeightBudget.coordinateBudget at ab
  linarith only [ab,real,imag,hn]
#print axioms loop_phase_budget
end NLARootTerminalContinuation
end
