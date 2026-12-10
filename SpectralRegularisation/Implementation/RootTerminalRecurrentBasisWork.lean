module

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

structure TerminalBasis (n : ℕ) (s : MachineState) : Prop where
  live : StoredSpans n s.indices
  xw : matrix n s 120002*matrix n s 120003=1
  wx : matrix n s 120003*matrix n s 120002=1
  diag : matrix n s 120001=matrix n s 120002*diagonal (nodes n s)*matrix n s 120003
  inj : Function.Injective (nodes n s)
  simple : (matrix n s 120001).charpoly.Separable
  node_norm : ∀ i : Fin n,‖nodes n s i‖≤2

theorem recurrent_basis {p : Parameters} {A B E : CMatrix p.n} {b r s : MachineState}
    (h : TerminalRescan p A B E b r s) (frame : Frame b s) : TerminalBasis p.n s := by
  obtain ⟨cb,_,cx,cw,cv⟩:=read_after_selector frame h.installed.spans
  let m:=h.installed.materialized
  have B0 : matrix p.n s 120001=physicalB p.n b:=(matrix_words s (s.indices 120001) p.n).trans cb
  have X0 : matrix p.n s 120002=physicalX p.n b:=(matrix_words s (s.indices 120002) p.n).trans cx
  have W0 : matrix p.n s 120003=physicalW p.n b:=(matrix_words s (s.indices 120003) p.n).trans cw
  have V0 : nodes p.n s=physicalValues p.n b:=cv
  refine ⟨frame_spans frame h.installed.spans,?_,?_,?_,?_,?_,?_⟩
  · rw [X0,W0];exact m.right_inverse
  · rw [W0,X0];exact m.left_inverse
  · rw [B0,X0,W0,V0];exact m.diagonalization
  · rw [V0];exact m.injective
  · rw [B0];exact m.simple
  · intro j
    rw [V0]
    have root:=(isRoot_of_diagonalization_iff _ _ _ _ m.left_inverse m.diagonalization _).2 ⟨j,rfl⟩
    exact (NLASpectralBounds.charpoly_root_norm_le_matrix_norm _ _ root).trans h.installed.norm.le

theorem recurrent_avoidance_gain (p : Parameters) {s f : MachineState} {i : Fin p.n}
    (g : TerminalBasis p.n s) (d : Directions p.n s f i) (small : p.n<1048576)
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
  have act : ¬accelerated p:=by
    intro x;have := x.2;norm_num at this;omega
  constructor
  · change ∀ j,¬(B p.n f+((p.radius:ℂ)*z) • F p.n f).charpoly.IsRoot (nodes p.n s j)
    rw [hb,hd]
    exact mk.2.2.2 _ nonzero
  · dsimp only [y] at retention ⊢
    rw [hb,hd] at phase retention ⊢
    exact terminal_phase_gain p act _ E _ _ _ g.xw g.wx g.diag g.inj i _ _ d.row_lower d.row_upper d.col_lower d.col_upper violation Ab weight z C phase correction retention
end NLARootTerminalContinuation
end
