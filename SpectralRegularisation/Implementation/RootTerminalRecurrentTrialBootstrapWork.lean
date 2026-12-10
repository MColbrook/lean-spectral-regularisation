module

public import SpectralRegularisation.Implementation.RootTerminalRecurrentSpectralBoundsWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentTrialWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootTerminalExecution NLARootTerminalPhase NLARootLiteralFirstSelection NLARootRecurrentSelector
  NLARootInstalledArrayViews NLARootFirstIndividualPencil NLARootTerminalDirection
  NLAIndividualCoordinateAdjustment NLARootOldPoleInitialBounds
open scoped Matrix.Norms.L2Operator BigOperators

theorem recurrent_direction_step_norm (p : Parameters) {s f : MachineState} {i : Fin p.n}
    (g : TerminalBasis p.n s) (d : Directions p.n s f i) (E : CMatrix p.n) {z c : ℂ} {amp : ℕ}
    (ph : PhaseChoice p ⟨B p.n f,E⟩ (F p.n f) (F p.n f) amp c z) :
    ‖((p.radius:ℂ)*z) • F p.n f‖≤2*p.radius := by
  let D:=terminalPencil (matrix p.n s 120001) (matrix p.n s 120002) (matrix p.n s 120003)
    (nodes p.n s) g.xw g.wx g.diag g.inj i (f.registers 129031) (f.registers 129032)
  have hd : F p.n f=outerProduct D.u D.v:=by
    unfold F;rw [d.left,d.right,NLARootFirstIndividualUpdate.adjusted_outer];rfl
  have mk:=targeted (by have:=p.order;omega : 1≤p.n) _ _ g.xw g.wx i
    _ _ d.row_lower d.row_upper d.col_lower d.col_upper
  have vnorm : ‖euclidean D.v‖≤1 := (euclidean_star_norm _).le.trans mk.2.1
  have size:=NLARootOldPoleDiscriminant.outer_norm_le_one D.u D.v mk.1 vnorm
  rw [←hd] at size
  have zr:=phase_radius_square p _ _ _ _ _ _ ph
  have z2 : ‖z‖≤2:=by nlinarith only [zr,sq_nonneg (‖z‖-1)]
  rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.radius_positive]
  calc
    _≤(p.radius*2)*1 := mul_le_mul (mul_le_mul_of_nonneg_left z2 p.radius_positive.le) size (norm_nonneg _) (mul_nonneg p.radius_positive.le (by norm_num))
    _=2*p.radius := by ring

theorem recurrent_terminal_trial_bootstrap {p : Parameters} {A : CMatrix p.n} {seed : Program} {δ : ℝ} {sel old b r s f : MachineState}
    {z0 z c : ℂ} {i j : Fin p.n} {amp : ℕ}
    (h : Result p.n A δ seed p sel) (d0 : Directions p.n sel old i) (normA : ‖A‖≤1)
    (returned : TerminalRescan p A (B p.n old) (((p.radius:ℂ)*z0) • F p.n old) b r s)
    (frame : Frame b s) (d : Directions p.n s f j)
    (ph : PhaseChoice p ⟨B p.n f,physicalE p.n b⟩ (F p.n f) (F p.n f) amp c z)
    (gain : potential p ⟨B p.n f,physicalE p.n b⟩+1≤
      potential p (phasePoint p ⟨B p.n f,physicalE p.n b⟩ (F p.n f) (F p.n f) z)) :
    let y:=phasePoint p ⟨B p.n f,physicalE p.n b⟩ (F p.n f) (F p.n f) z
    frob y.E<p.delta/(2:ℝ)^10 ∧ ‖y.B-A‖<p.delta/3 ∧ ‖y.B‖<2 ∧ G0 p<‖y.B.charpoly.discr‖ ∧
      y.B.charpoly.Separable := by
  intro y
  let E0:=((p.radius:ℂ)*z0) • F p.n old
  let U:=((p.radius:ℂ)*z) • F p.n f
  let m:=returned.installed.materialized
  let g:=recurrent_basis returned frame
  obtain ⟨cb,_,_,_,_⟩:=read_after_selector frame returned.installed.spans
  have oldB : B p.n f=physicalB p.n b:=(old_matrix d _ d.current_B (by simpa only [Nat.mul_assoc] using g.live.current)).trans
    ((matrix_words s (s.indices 120001) p.n).trans cb)
  obtain ⟨_,close,_,_,_⟩:=installed_terminal_bootstrap h d0 normA returned.installed
  have size:=recurrent_direction_step_norm p g d _ ph
  have rb:=radius_small p
  have small : ‖U‖≤p.delta/1024:=by change ‖U‖≤2*p.radius at size;linarith only [p.delta_positive,rb,size]
  have yn : ‖y.B‖≤2:=by
    have q:=norm_add_le (B p.n f) U
    have closen : ‖physicalB p.n b‖≤‖physicalB p.n b-A‖+‖A‖:=by simpa using norm_add_le (physicalB p.n b-A) A
    change ‖B p.n f+U‖≤2
    rw [oldB] at q
    rw [oldB]
    linarith only [q,closen,small,close,normA,p.delta_half]
  have seedRef:=current_reference h.reference d0
  have hn : 1≤p.n:=by have:=p.order;omega
  have gap:=seedRef.node_gap
  rw [←h.parameter_delta] at gap
  have low:=NLARootOldPoleSeedDiscriminant.charpoly_discr_lower hn (B p.n old) _ _ _ seedRef.inverse.2
    seedRef.diagonalization (p.delta/(8*(p.n:ℝ))) (by have:=p.delta_positive;positivity) gap
  have dist : ‖B p.n old-A‖<p.delta/4:=h.parameter_delta ▸ seedRef.error
  have nz0:=NLABrentKungPencilAlgebra.monic_separable_discr_ne_zero _ (physicalB p.n b).charpoly_monic m.simple
  have nz : y.B.charpoly.discr≠0:=weighted_trial_discriminant (B p.n f) _ _ f (oldB ▸ nz0) ph
  have proxy : proxyError (B p.n old) y≤eta p:=by
    change frob (B p.n f+U-B p.n old-(physicalE p.n b+U))≤eta p
    have e:physicalE p.n b=E0:=m.error
    rw [oldB,e,show physicalB p.n b+U-B p.n old-(E0+U)=physicalB p.n b-(B p.n old+E0) by abel]
    exact m.small
  have tp : 1≤(T p:ℝ):=by
    have npos : 0<p.n:=by omega
    have lpos:=p.level_positive
    have t : 0<T p:=by unfold T;positivity
    exact_mod_cast t
  have mass : eta p≤(T p:ℝ)*eta p:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right tp (eta_positive p).le
  have start : potential p ⟨B p.n old,0⟩=Real.log ‖(B p.n old).charpoly.discr‖:=by simp [potential,frobeniusSquared]
  have prev:=returned.installed.gain
  rw [start] at prev
  change potential p ⟨B p.n f,physicalE p.n b⟩+1≤potential p y at gain
  rw [oldB] at gain
  exact bootstrap_from_derived_floor p A _ y normA dist low nz yn (proxy.trans mass) (by linarith only [prev,gain])
end NLARootTerminalContinuation
end
