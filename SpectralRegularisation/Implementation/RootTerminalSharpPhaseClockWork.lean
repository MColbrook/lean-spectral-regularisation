module

public import SpectralRegularisation.Implementation.RootGeneralTerminalGainWork
public import SpectralRegularisation.Implementation.RootTerminalLoopPhaseBudgetWork
public import SpectralRegularisation.Implementation.RootPhaseMultiplierSharpWork
public import SpectralRegularisation.Implementation.RootPhaseFrobeniusTraceWork
public import SpectralRegularisation.Implementation.RootIndividualPhaseLevelClockWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootTerminalExecution NLARootIndividualReference NLABalancedRecoveryStageSequence NLARootLiteralFirstSelection
  NLARootInstalledArrayViews NLARootTerminalDirection NLARootFirstIndividualPencil NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator

theorem direction_frobenius_one (p : Parameters) {s f : MachineState} {i : Fin p.n}
    (g : TerminalBasis p.n s) (d : Directions p.n s f i)
    (violation : Qterm p<‖basisProjector (matrix p.n s 120002) (matrix p.n s 120003) i‖ /
      NLASpectralBounds.nearestGap (nodes p.n s) i) : frob (F p.n f)≤1 := by
  let D:=terminalPencil (matrix p.n s 120001) (matrix p.n s 120002) (matrix p.n s 120003)
    (nodes p.n s) g.xw g.wx g.diag g.inj i (f.registers 129031) (f.registers 129032)
  have hd : F p.n f=outerProduct D.u D.v:=by
    unfold F
    rw [d.left,d.right,NLARootFirstIndividualUpdate.adjusted_outer]
    rfl
  have mk:=marked_and_avoids p _ _ _ _ g.xw g.wx g.diag g.inj i _ _ d.row_lower d.row_upper d.col_lower d.col_upper violation
  have cap:=outer_frobenius_cap D.u D.v mk.1 mk.2.1
  rw [hd,frob]
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt cap

theorem terminal_sharp_amplitude {p : Parameters} {A base : CMatrix p.n} {j : ℕ}
    (seed : TerminalSeed p A base) {x : Point p.n} (ledger : TerminalLedger p base j x)
    (direction : CMatrix p.n) (unit : frob direction≤1) {amp : ℕ}
    (bound : (amp:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget (coefficient p x.E direction)) :
    (amp:ℝ)≤2+128*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)) := by
  have e0:=(terminal_ledger_window seed ledger).1
  have energy : frob x.E≤p.delta:=by linarith only [e0,p.delta_positive]
  have ep : 0≤frob x.E:=Real.sqrt_nonneg _
  have tr:=trace_le_frobenius_product x.E direction
  have trace : ‖Matrix.trace (x.Eᴴ*direction)‖ ≤ p.delta:=
    tr.trans ((mul_le_of_le_one_right ep unit).trans energy)
  have np : 0≤nu p:=by dsimp [nu];positivity
  have mulpos : 0≤2*nu p*p.radius:=by have:=p.radius_positive;positivity
  have scalar : ‖coefficient p x.E direction‖≤32*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)) := by
    rw [coefficient,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg mulpos]
    exact (mul_le_mul_of_nonneg_left trace mulpos).trans (phase_multiplier_sharp p)
  have re:=Complex.abs_re_le_norm (coefficient p x.E direction)
  have im:=Complex.abs_im_le_norm (coefficient p x.E direction)
  unfold NLADyadicWeightBudget.coordinateBudget at bound
  linarith only [bound,re,im,scalar]

#print axioms direction_frobenius_one
#print axioms terminal_sharp_amplitude
end NLARootTerminalContinuation
end
