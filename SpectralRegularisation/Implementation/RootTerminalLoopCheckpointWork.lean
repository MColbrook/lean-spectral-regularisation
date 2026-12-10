module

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

structure LoopCheckpoint (p : Parameters) (base : CMatrix p.n) (k : ℕ) (s : MachineState) : Prop where
  witness : ∃ (b r : MachineState) (trial proxy : CMatrix p.n),
    Materialized p trial proxy b ∧ TerminalLedger p base k ⟨physicalB p.n b,physicalE p.n b⟩ ∧
    InstalledNorms p b ∧ LoopScan p b r s ∧ LoopControls p s

theorem loop_checkpoint_ready {p : Parameters} {base : CMatrix p.n} {k : ℕ} {s : MachineState}
    (h : LoopCheckpoint p base k s) : LoopCheckpoint p base k (NLARootTerminalLoop.ready s) := by
  obtain ⟨b,r,B,E,m,h,fit,scan,c⟩:=h.witness
  exact ⟨b,r,B,E,m,h,fit,loop_scan_scratch scan,loop_controls_ready c⟩

theorem loop_checkpoint_bound {p : Parameters} {A base : CMatrix p.n} {k : ℕ} {s : MachineState}
    (seed : TerminalSeed p A base) (h : LoopCheckpoint p base k s) : k<T p := by
  obtain ⟨_,_,_,_,_,ledger,_,_,_⟩:=h.witness
  exact terminal_ledger_length seed ledger

theorem loop_checkpoint_done {p : Parameters} {A base : CMatrix p.n} {k : ℕ} {s : MachineState} (body : Program)
    (seed : TerminalSeed p A base) (small : p.n<1048576) (h : LoopCheckpoint p base k s) (zero : s.indices 114013=0) :
    CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A (NLARootTerminalLoop.exitState body s)) := by
  obtain ⟨b,r,B,E,m,ledger,fit,scan,c⟩:=(loop_checkpoint_ready h).witness
  have zr : (NLARootTerminalLoop.ready s).indices 114013=0:=by
    simpa [NLARootTerminalLoop.ready,Function.update_apply] using zero
  have good:=loop_zero_correct seed ledger m scan small zr
  exact good
#print axioms loop_checkpoint_bound
#print axioms loop_checkpoint_done
end NLARootTerminalContinuation
end
