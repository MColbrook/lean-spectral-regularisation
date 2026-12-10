module

public import SpectralRegularisation.Implementation.RootTerminalLoopSpectrumWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootTerminalExecution NLARootTerminalPhase NLARootLiteralFirstSelection NLARootRecurrentSelector
  NLARootInstalledArrayViews NLARootFirstIndividualPencil NLARootTerminalDirection
  NLAIndividualCoordinateAdjustment NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator

theorem loop_accept_corrected {p : Parameters} {A base trial proxy : CMatrix p.n} {k : ℕ} {b scan f final : MachineState}
    {z c : ℂ} {j : Fin p.n} {amp : ℕ}
    (seed : TerminalSeed p A base) (h : TerminalLedger p base k ⟨physicalB p.n b,physicalE p.n b⟩)
    (m : Materialized p trial proxy b) (spans : StoredSpans p.n b.indices) (frame : Frame b scan)
    (d : Directions p.n scan f j)
    (ph : PhaseChoice p ⟨B p.n f,physicalE p.n b⟩ (F p.n f) (F p.n f) amp c z)
    (next : Materialized p (B p.n f+((p.radius:ℂ)*z) • F p.n f) (physicalE p.n b+((p.radius:ℂ)*z) • F p.n f) final)
    (improvement : potential p ⟨B p.n f,physicalE p.n b⟩+1≤potential p ⟨physicalB p.n final,physicalE p.n final⟩) :
    TerminalLedger p base (k+1) ⟨physicalB p.n final,physicalE p.n final⟩ := by
  let U:=((p.radius:ℂ)*z) • F p.n f
  let C:=physicalB p.n final-(B p.n f+U)
  let g:=loop_basis seed h m spans frame
  obtain ⟨cb,_,_,_,_⟩:=read_after_selector frame spans
  have eqB : B p.n f=physicalB p.n b:=(old_matrix d _ d.current_B (by simpa only [Nat.mul_assoc] using g.live.current)).trans
    ((matrix_words scan (scan.indices 120001) p.n).trans cb)
  have size:=recurrent_direction_step_norm p g d _ ph
  have errEq : physicalE p.n final=physicalE p.n b+U:=next.error
  have valEq : physicalB p.n b+U+C=physicalB p.n final:=by dsimp only [C];rw [eqB];abel
  have prog : potential p ⟨physicalB p.n b,physicalE p.n b⟩+1≤potential p ⟨physicalB p.n b+U+C,physicalE p.n b+U⟩:=by
    rw [valEq,←errEq,←eqB];exact improvement
  have ok:=terminal_ledger_step seed h U C size next.small (by rw [valEq];exact next.simple) prog
  simpa only [valEq,←errEq] using ok
#print axioms loop_accept_corrected
end NLARootTerminalContinuation
end
