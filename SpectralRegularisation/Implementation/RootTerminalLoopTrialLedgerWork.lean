module

public import SpectralRegularisation.Implementation.RootTerminalLoopSpectrumWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootTerminalExecution NLARootTerminalPhase NLARootLiteralFirstSelection NLARootRecurrentSelector
  NLARootInstalledArrayViews NLARootFirstIndividualPencil NLARootTerminalDirection
  NLAIndividualCoordinateAdjustment NLARootOldPoleInitialBounds NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator BigOperators

theorem loop_trial_ledger {p : Parameters} {A base trial proxy : CMatrix p.n} {k : ℕ} {b s f : MachineState}
    {z c : ℂ} {j : Fin p.n} {amp : ℕ}
    (seed : TerminalSeed p A base) (h : TerminalLedger p base k ⟨physicalB p.n b,physicalE p.n b⟩)
    (m : Materialized p trial proxy b) (spans : StoredSpans p.n b.indices) (frame : Frame b s) (d : Directions p.n s f j)
    (ph : PhaseChoice p ⟨B p.n f,physicalE p.n b⟩ (F p.n f) (F p.n f) amp c z)
    (gain : potential p ⟨B p.n f,physicalE p.n b⟩+1≤
      potential p (phasePoint p ⟨B p.n f,physicalE p.n b⟩ (F p.n f) (F p.n f) z)) :
    let y:=phasePoint p ⟨B p.n f,physicalE p.n b⟩ (F p.n f) (F p.n f) z
    TerminalLedger p base (k+1) y := by
  intro y
  let U:=((p.radius:ℂ)*z) • F p.n f
  let g:=loop_basis seed h m spans frame
  obtain ⟨cb,_,_,_,_⟩:=read_after_selector frame spans
  have eqB : B p.n f=physicalB p.n b:=(old_matrix d _ d.current_B (by simpa only [Nat.mul_assoc] using g.live.current)).trans
    ((matrix_words s (s.indices 120001) p.n).trans cb)
  have size:=recurrent_direction_step_norm p g d _ ph
  have initial:=NLABrentKungPencilAlgebra.monic_separable_discr_ne_zero _ (physicalB p.n b).charpoly_monic m.simple
  have nz : y.B.charpoly.discr≠0:=weighted_trial_discriminant (B p.n f) _ _ f (eqB ▸ initial) ph
  have simple:=separable_of_discr_lower (by have:=p.order;omega : 1≤p.n) y.B ‖y.B.charpoly.discr‖
    (norm_pos_iff.mpr nz) le_rfl
  change TerminalLedger p base (k+1) ⟨B p.n f+U,physicalE p.n b+U⟩
  change (B p.n f+U).charpoly.Separable at simple
  change potential p ⟨B p.n f,physicalE p.n b⟩+1≤potential p ⟨B p.n f+U,physicalE p.n b+U⟩ at gain
  rw [eqB] at gain simple ⊢
  have tiny : frob (0:CMatrix p.n)≤eta p:=by simpa [frob,frobeniusSquared] using (eta_positive p).le
  simpa only [add_zero] using terminal_ledger_step seed h U 0 size tiny (by simpa only [add_zero] using simple)
    (by simpa only [add_zero] using gain)

#print axioms loop_trial_ledger
end NLARootTerminalContinuation
end
