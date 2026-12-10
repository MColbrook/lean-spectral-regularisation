module

public import SpectralRegularisation.Implementation.RootTerminalRecurrentBasisWork
public import SpectralRegularisation.Implementation.RootTerminalRescanArraysWork
public import SpectralRegularisation.Implementation.RootTerminalPencilGeometryWork
public import SpectralRegularisation.Implementation.RootInstalledArrayViewsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootTerminalExecution NLARootIndividualReference NLABalancedRecoveryStageSequence NLARootLiteralFirstSelection
  NLARootInstalledArrayViews NLARootTerminalDirection NLARootFirstIndividualPencil NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator

theorem recurrent_avoidance_gain_terminal (p : Parameters) {s f : MachineState} {i : Fin p.n}
    (g : TerminalBasis p.n s) (d : Directions p.n s f i) (terminal : ¬accelerated p)
    (violation : Qterm p<‖basisProjector (matrix p.n s 120002) (matrix p.n s 120003) i‖ /
      NLASpectralBounds.nearestGap (nodes p.n s) i)
    (E C : CMatrix p.n) (Ab : ℕ) (weight z : ℂ)
    (phase : PhaseChoice p ⟨B p.n f,E⟩ (F p.n f) (F p.n f) Ab weight z) :
    let y:=phasePoint p ⟨B p.n f,E⟩ (F p.n f) (F p.n f) z
    frob C≤eta p → (9/10:ℝ)*‖y.B.charpoly.discr‖≤‖(corrected y C).B.charpoly.discr‖ →
    (∀ j,¬y.B.charpoly.IsRoot (nodes p.n s j)) ∧ potential p y≥potential p ⟨B p.n f,E⟩+1 ∧
      potential p (corrected y C)≥potential p ⟨B p.n f,E⟩+1 := by
  intro y correction retention
  let D:=terminalPencil (matrix p.n s 120001) (matrix p.n s 120002) (matrix p.n s 120003)
    (nodes p.n s) g.xw g.wx g.diag g.inj i (f.registers 129031) (f.registers 129032)
  have hb : B p.n f=matrix p.n s 120001:=old_matrix d _ d.current_B (by simpa only [Nat.mul_assoc] using g.live.current)
  have hd : F p.n f=outerProduct D.u D.v:=by
    unfold F
    rw [d.left,d.right,NLARootFirstIndividualUpdate.adjusted_outer]
    rfl
  have mk:=marked_and_avoids p _ _ _ _ g.xw g.wx g.diag g.inj i _ _ d.row_lower d.row_upper d.col_lower d.col_upper violation
  have nonzero : (p.radius:ℂ)*z≠0:=by
    apply mul_ne_zero (by exact_mod_cast p.radius_positive.ne')
    intro eq
    have rr:=phase.radius.1
    rw [eq,norm_zero] at rr
    norm_num at rr
  have act := terminal
  constructor
  · change ∀ j,¬(B p.n f+((p.radius:ℂ)*z) • F p.n f).charpoly.IsRoot (nodes p.n s j)
    rw [hb,hd]
    exact mk.2.2.2 _ nonzero
  · dsimp only [y] at retention ⊢
    rw [hb,hd] at phase retention ⊢
    exact terminal_phase_gain p act _ E _ _ _ g.xw g.wx g.diag g.inj i _ _ d.row_lower d.row_upper d.col_lower d.col_upper violation Ab weight z C phase correction retention
end NLARootTerminalContinuation
end
