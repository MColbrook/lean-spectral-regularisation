module

public import SpectralRegularisation.Implementation.RootGeneralTerminalZeroWork
public import SpectralRegularisation.Implementation.RootTerminalLoopCheckpointWork
public import SpectralRegularisation.Implementation.RootTerminalLoopCompilerWork
public import SpectralRegularisation.Implementation.RootTerminalLoopZeroWork
public import SpectralRegularisation.Implementation.RootTerminalLoopControlsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootTerminalDirection
  NLARootIndividualReference NLAIndividualReferenceSelector NLARootRecurrentSelector NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator

theorem loop_checkpoint_done_terminal {p : Parameters} {A base : CMatrix p.n} {k : ℕ} {s : MachineState} (body : Program)
    (seed : TerminalSeed p A base) (h : LoopCheckpoint p base k s) (zero : s.indices 114013=0) :
    CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A (NLARootTerminalLoop.exitState body s)) := by
  obtain ⟨b,r,B,E,m,ledger,fit,scan,c⟩:=(loop_checkpoint_ready h).witness
  have zr : (NLARootTerminalLoop.ready s).indices 114013=0:=by
    simpa [NLARootTerminalLoop.ready,Function.update_apply] using zero
  have good:=loop_zero_correct_terminal seed ledger m scan zr
  exact good

#print axioms loop_checkpoint_done_terminal
end NLARootTerminalContinuation
end
