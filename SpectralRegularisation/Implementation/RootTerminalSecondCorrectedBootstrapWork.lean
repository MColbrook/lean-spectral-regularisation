module

public import SpectralRegularisation.Implementation.RootTerminalRecurrentTrialBootstrapWork
public import SpectralRegularisation.Implementation.RootIndividualCorrectionDistanceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootTerminalExecution NLARootTerminalPhase NLARootLiteralFirstSelection NLARootRecurrentSelector
  NLARootInstalledArrayViews NLARootFirstIndividualPencil NLARootTerminalDirection
open scoped Matrix.Norms.L2Operator

theorem terminal_second_corrected_bootstrap {p : Parameters} {A : CMatrix p.n} {seed : Program} {δ : ℝ}
    {sel old b r s f last : MachineState} {z0 : ℂ} {i j : Fin p.n}
    (h : Result p.n A δ seed p sel) (d0 : Directions p.n sel old i) (normA : ‖A‖≤1)
    (returned : TerminalRescan p A (B p.n old) (((p.radius:ℂ)*z0) • F p.n old) b r s)
    (frame : Frame b s) (d : Directions p.n s f j) (U : CMatrix p.n)
    (trialClose : ‖B p.n f+U-A‖<p.delta/3)
    (m : Materialized p (B p.n f+U) (physicalE p.n b+U) last)
    (gain : potential p ⟨B p.n f,physicalE p.n b⟩+1≤
      potential p ⟨physicalB p.n last,physicalE p.n last⟩) :
    frob (physicalE p.n last)<p.delta/(2:ℝ)^10 ∧ ‖physicalB p.n last-A‖<p.delta/3 ∧ ‖physicalB p.n last‖<2 ∧
      G0 p<‖(physicalB p.n last).charpoly.discr‖ ∧ (physicalB p.n last).charpoly.Separable := by
  let base:=B p.n old
  let E0:=((p.radius:ℂ)*z0) • F p.n old
  let oldCorrection:=physicalB p.n b-(base+E0)
  let newCorrection:=physicalB p.n last-(B p.n f+U)
  let x : Point p.n:=⟨physicalB p.n last,physicalE p.n last⟩
  let g:=recurrent_basis returned frame
  obtain ⟨cb,_,_,_,_⟩:=read_after_selector frame returned.installed.spans
  have oldB : B p.n f=physicalB p.n b:=(old_matrix d _ d.current_B (by simpa only [Nat.mul_assoc] using g.live.current)).trans
    ((matrix_words s (s.indices 120001) p.n).trans cb)
  have oldE : physicalE p.n b=E0:=returned.installed.materialized.error
  have low0:=returned.installed.materialized.small
  have low1:=m.small
  change frob oldCorrection≤eta p at low0
  change frob newCorrection≤eta p at low1
  have ce : B p.n f+U+newCorrection=physicalB p.n last:=by dsimp only [newCorrection];abel
  have close:=corrected_trial_close p A _ _ trialClose low1
  rw [ce] at close
  have nb : ‖physicalB p.n last‖<2:=by
    have q : ‖physicalB p.n last‖≤‖physicalB p.n last-A‖+‖A‖:=by simpa using norm_add_le (physicalB p.n last-A) A
    linarith only [q,close,normA,p.delta_half]
  have seedRef:=current_reference h.reference d0
  have hn : 1≤p.n:=by have:=p.order;omega
  have gap:=seedRef.node_gap
  rw [←h.parameter_delta] at gap
  have seedLow:=NLARootOldPoleSeedDiscriminant.charpoly_discr_lower hn base _ _ _ seedRef.inverse.2
    seedRef.diagonalization (p.delta/(8*(p.n:ℝ))) (by have:=p.delta_positive;positivity) gap
  have seedDist : ‖base-A‖<p.delta/4:=h.parameter_delta ▸ seedRef.error
  have nz:=NLABrentKungPencilAlgebra.monic_separable_discr_ne_zero _ (physicalB p.n last).charpoly_monic m.simple
  have sum : physicalB p.n last-base-physicalE p.n last=newCorrection+oldCorrection:=by
    dsimp only [newCorrection,oldCorrection];rw [m.error,oldB,oldE];abel
  have tiny : proxyError base x≤2*eta p:=by
    change frob (physicalB p.n last-base-physicalE p.n last)≤_
    rw [sum]
    linarith only [frob_add_le newCorrection oldCorrection,low0,low1]
  have tp : 2≤(T p:ℝ):=by
    have nbig:=p.order
    have lbig:=p.level_positive
    have np : 1≤p.n^2:=one_le_pow₀ hn
    have t : 2≤T p:=by unfold T;have q:=Nat.mul_le_mul np lbig;rw [one_mul] at q;rw [Nat.mul_assoc];omega
    exact_mod_cast t
  have cap : 2*eta p≤(T p:ℝ)*eta p:=mul_le_mul_of_nonneg_right tp (eta_positive p).le
  have start : potential p ⟨base,0⟩=Real.log ‖base.charpoly.discr‖:=by simp [potential,frobeniusSquared]
  have prev:=returned.installed.gain
  change potential p ⟨base,0⟩+1≤_ at prev
  rw [start] at prev
  rw [oldB] at gain
  exact bootstrap_from_derived_floor p A base x normA seedDist seedLow nz nb.le (tiny.trans cap) (by change _≤potential p ⟨physicalB p.n last,physicalE p.n last⟩;linarith only [prev,gain])
end NLARootTerminalContinuation
end
